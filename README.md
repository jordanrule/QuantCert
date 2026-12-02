# QuantCert

Lean 4 proofs that quantized AI-inference RTL does what its math says, for **every** input bit pattern, not a sample of test vectors. Licensed under the [MIT License](LICENSE).

## System flow

```mermaid
flowchart TD
    M["Fixed-weight model<br/>rational weights, biases, affine + ReLU"] -->|Layer.quantize| Q["QuantNetwork<br/>formats, shifts, integer ranges"]
    Q -->|"lower<br/>(lower_correct)"| C["typed Circuit AST"]
    D["Hand-written Circuit<br/>(>>>, ***, &&&, prims)"] --> C
    C -->|"compile<br/>(compile_correct)"| N["flat Netlist"]
    C -.->|pipeline cut| P["Pipe: registers, reset<br/>(pipeline_correct)"]
    N -->|toVerilog| V["Verilog"]
    P -->|toVerilogSeq| V
    V --> Y["Yosys: equivalence vs scripts/reference.sv + synthesis check"]

    Q -.->|"Safe: no intermediate wraps"| R["width receipts"]
    M -.->|"rational reference"| E["error bound in real units"]
    R -.-> E
    E -.->|"compiledError_sound"| N
```

Solid arrows are transformations; each is paired with a Lean theorem that it preserves behavior. Dotted arrows are side receipts: widths are proven sufficient, and the final netlist's output is within a stated real-valued distance of the rational model. The Verilog printer and Yosys are *not* proved; Yosys equivalence checks stand in for them.

```sh
bash scripts/verify.sh   # lake build + proof audit + emit Verilog + Yosys
```

## Example 1: the simplest useful circuit, one INT8 multiplier

```lean
def int8        : QType := ⟨8,  _, 1/128,   _, true⟩   -- signed, scale 1/128
def accumulator : QType := ⟨32, _, 1/16384, _, true⟩   -- scale = 1/128 * 1/128

def qMul : Circuit (.word int8 ⊗ .word int8) (.word accumulator) :=
  .prim (.mul int8 int8 accumulator (by decide +kernel))   -- proves scale equality
```

The type already rejects a product whose scale isn't `1/128 * 1/128`. The proof then says the 32-bit register never wraps:

```lean
theorem mul_register_exact (x y : BitVec 8) :
    (BitVec.ofInt 32 (x.toInt * y.toInt)).toInt = x.toInt * y.toInt
```

All 65,536 `(x, y)` pairs are covered by one statement. Chain it into a row of products, then requantize and apply ReLU, and the same style of theorem covers the whole layer:

```lean
def quantizedLayer : Circuit (rowType 1) (.word output8) :=
  qMatMul 1 >>> hwRequantize >>> qReLU      -- two products, INT32 sum, (acc+256)>>>9, ReLU

theorem layer_exact (x y z t : BitVec 8) :
    (evalCircuit quantizedLayer ((x, y), (z, t))).toInt =
      max 0 (hwRequantizeInt (x.toInt * y.toInt + z.toInt * t.toInt) 1 9)
```

Here is what is verified, and how:

| Question | Receipt |
|---|---|
| Does the INT32 sum wrap? | `dotProduct_no_overflow`: `K * 16384 < 2^(W-1)` suffices for `K` INT8 pairs |
| Does the INT8 narrowing clip? | `layer_narrowing_safe` |
| How far is `>>> 9` from multiplying by the real scale ratio? | `hwRequantize_approx`: `\|result - acc * realScale\| <= \|acc\| * deltaScale + 1` (here `deltaScale = 0`) |
| Does the Verilog agree? | Yosys `equiv_simple` against `scripts/reference.sv` |

Primitives wrap on storage; saturation is an explicit `clip`.

## Example 2: a circuit too big to test by corners

`QuantCert/Examples/CertifiedModel.lean` builds a `2 -> 2 -> 1` ReLU network with unsigned activations, a signed output, nonzero zero points, two different weight formats in layer one, and weights (like `-1/3`, `5/16`) that quantization cannot represent exactly.

```lean
def first  : QuantLayer 2 2 input8 hidden8 :=
  firstReference.quantize input8 hidden8
    (fun j => if j.val = 0 then weight8 else channelWeight8) (fun _ => 6) 16 32 (by decide) (by decide)
def second : QuantLayer 2 1 hidden8 output8 := ...
def classifier : QuantNetwork 2 1 input8 output8 := .cons first (.cons second .done)
```

Corner inputs cannot validate this: the worst error sits at interior points where rounding of two layers, multiplier approximation, and clipping interact, and an overflow may occur only for an unlucky mix of centered operands. Instead, interval analysis computes every intermediate range from the actual weights, and the kernel checks it:

```lean
theorem classifier_safe            : classifier.Safe inputBox := by decide +kernel
theorem classifier_output_range    : classifier.outputRange inputBox 0 = ⟨-7, 4⟩ := by decide +kernel
theorem classifier_error_budget    :
    classifier.outputError inputBox (fun _ => input8.scale / 2) 0 ≤ 1/3 := by decide +kernel
```

These combine into one statement about the real RTL netlist:

```lean
theorem classifier_compiled_error (x : Fin 2 → Rat) (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) ... :
    ratAbs (output8.decode (codes output8 <netlist output on encoded x>) 0
            - classifier.reference.eval x 0) ≤ 1/3
```

For every rational input in `[-1,1]^2`, the compiled design is within `1/3` of the exact rational model. The same pipeline rejects bad widths instead of silently wrapping:

```lean
theorem rejects_undersized_accumulator    : ¬undersizedAccumulator.Safe inputBox     -- 8-bit accumulator
theorem rejects_rounding_addition_width   : ¬roundingAdditionTooNarrow.Safe inputBox -- 11-bit temp: needs 1032 > 1023
theorem tighter_first_safe                : tighterFirst.Safe inputBox               -- 9-bit acc / 12-bit temp is OK
```

The emitted `certified_model` is also checked by Yosys against an independent reference over all 65,536 input combinations. `classifier_full_codes_safe` proves no intermediate wraps over the full `[0,255]^2` code domain, which is larger than the box the `1/3` bound covers.

Inspect or adapt it in Lean:

```lean
import QuantCert.ModelTests
open QuantCert.Model QuantCert.Model.Examples
#eval decide (classifier.Safe inputBox)
#eval first.accRange inputBox 1
#eval QuantCert.toVerilog "my_model" classifier.lower
```

### Pipelining and ROM

`pipeline cutHeavy c` inserts registers after multipliers, requantizers, and ROMs and delay-matches parallel branches. With a 12-entry weight ROM (`weights : List Int`):

```lean
theorem pipelinedLayer_correct (s0 : PState pipelinedLayer) (rst : Nat → Bool) (x : Nat → Value (rowType 1))
    (h0 : rst 0 = true) (hr : ∀ t, 0 < t → rst t = false) (t : Nat) (ht : 3 ≤ t) :
    pipelinedLayer.output s0 rst x t = evalCircuit quantizedLayer (x (t - 2))

theorem romMac_exact (a : BitVec 4) (x : BitVec 8) :
    (evalCircuit romMac (a, x)).toInt = weights.getD a.toNat 0 * x.toInt   -- zero past the table
```

From any power-up register state, once reset is applied and released, output at cycle `t` is the combinational result from cycle `t - 2`. Earlier outputs are not claimed meaningful.

## Build and verify

Install [Lean via elan](https://lean-lang.org/install/) (pinned to 4.24.0, no external Lean dependencies) and, for RTL checks, Yosys (`brew install yosys`).

```sh
lake build
.lake/build/bin/emit > build/designs.v   # quantized_layer, certified_model, primitive_regressions, rom_mac, pipelined_*
bash scripts/verify.sh                   # fails on any proof, axiom (sorry / native eval), or Yosys failure
yosys -Q -T -l build/yosys.log scripts/verify.ys   # rerun only the RTL checks
```

Sequential note: `pipelined_rom_mac` is checked by Yosys `sat -seq 4` (bounded, from arbitrary power-up). `pipelined_layer` is only synthesized and structure-checked; its cycle behavior rests on the Lean theorem.

## Source map

| File | Contents |
|---|---|
| `Core`, `Quant`, `Compiler`, `Semantics` | Circuit AST and laws, quantization types, netlist compiler and `compile_correct` |
| `Sequential`, `SequentialRTL` | `Pipe`, pipelining pass, reset/refinement theorems, sequential Verilog |
| `Model`, `ModelRange`, `ModelError`, `ModelLowering` | Quantized networks, width certificates, error budgets, lowering |
| `Examples/*` | The worked examples above |
| `*Tests`, `Main.lean`, `scripts/` | Regressions, emission entry point, audit, Yosys reference and flow |

## What this does not cover

Not tape-out sign-off. Timing closure, CDC, real memories, power, physical design, DFT, foundry rules, the Verilog printer and Yosys themselves, and accuracy on real datasets depend on PDKs, layout, or data outside the RTL semantics, so they are checked empirically by the usual tools. Within QuantCert: one clock, synchronous reset, ReLU/affine layers only (no convolutions or framework import), and error bounds that are interval-based and can be loose. Use proven widths and latencies as inputs to that flow, and the emitted RTL as the reference for equivalence checking the synthesized netlist.

## Acknowledgments

With appreciation to [Conal Elliott](https://github.com/conal) for *[Timely Computation](https://conal.net/papers/timely-computation/)*, which inspired aspects of QuantCert's compositional approach to circuit semantics and correctness.
