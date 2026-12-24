import Near.Time
import Near.Binary
import Near.StageGrades

/-!
# Safety of the complete program with a variable depth
-/
namespace WM.Bits.Interfaces
open WM.Near
def Whole : Prop :=
  ∀ (t : Near.Plan) [Data (Chain.Params t.H)] [Data (Chain.State t.H)]
    [Data (Wire.Bank ℝ t.H)], StageInv t.D t.J t.H Grade.bot Grade.bot →
    ForestInv t.H Grade.bot →
    SafeM (Near.program t) Grade.bot finalGrade

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

run_meta do
  NearProof.generate ``Whole `WM.Bits.Interfaces.whole 2

end WM.Bits.Interfaces

namespace WM.Near
open Bits Bits.Interfaces

theorem certified (t : Plan) : SafeM (program t) Grade.bot finalGrade := by
  obtain ⟨dp,ds,hi⟩ := stage t.D t.J t.H
  obtain ⟨db,hf⟩ := forest t.H
  exact @whole t dp ds db hi hf

end WM.Near
