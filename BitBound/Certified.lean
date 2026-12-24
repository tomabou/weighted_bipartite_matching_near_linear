import WeightedMatching
import BitBound.Proof.Derive

/-!
# A certificate for the actual weighted matching program

The only input to the proof generator is the constant `WM.program`.
The generated declaration `WM.Bits.program_grade` has type
`SafeM program Grade.bot g` for an explicit output grade `g`.
Every generated declaration is a kernel-checked theorem.
-/
open Lean Meta WM.Bits.Proof

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
set_option Elab.async false in
run_meta do
  inspectCode (mkConst ``WM.program) fun g root =>
    derive g root (analyze g root) `WM.Bits.program_grade

theorem WM.Bits.certified : ∃ g, WM.Bits.SafeM WM.program WM.Bits.Grade.bot g :=
  ⟨_,WM.Bits.program_grade⟩
