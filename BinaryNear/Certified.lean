import BinaryNear.Time
import Near.StageGrades
import Near.Binary
import Near.Trace.Invariance

/-! The second program has its own safety certificate, including the
union-find tree and every scan used to filter original edge records. -/
namespace WM.Bits.Interfaces
open WM.BinaryNear

def BinaryWhole : Prop :=
  ∀ (t : Near.Plan) [Data (Chain.Params t.H)] [Data (Chain.State t.H)]
    [Data (Wire.Bank ℝ t.H)], StageInv t.D t.J t.H Grade.bot Grade.bot →
    ForestInv t.H Grade.bot →
    SafeM (binaryProgram t) Grade.bot finalGrade

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

run_meta do
  NearProof.generate ``BinaryWhole `WM.Bits.Interfaces.binaryWhole 2

end WM.Bits.Interfaces

namespace WM.BinaryNear
open Bits Bits.Interfaces Near

theorem certified (t : Plan) : SafeM (binaryProgram t) Grade.bot finalGrade := by
  obtain ⟨dp,ds,hi⟩ := stage t.D t.J t.H
  obtain ⟨db,hf⟩ := forest t.H
  exact @binaryWhole t dp ds db hi hf

theorem traces (t : Plan) (G : Instance ℝ) (u v : Memory) :
    (binaryProgram t).trace G.input u = (binaryProgram t).trace G.input v := by
  obtain ⟨_,h⟩ := solves t
  exact both_trace h G u v

theorem intermediate {t : Plan} {C : ℕ}
    (H : Instance ℚ) {s : Memory} (hi : ok (Bits.initial H) Grade.bot s)
    (ht : Cost t.p C (embed H).m ((binaryProgram t).observe (embed H).input s).time) :
    ∀ x ∈ (binaryProgram t).trace (embed H).input s, Encoded (exponent C (inputBits H)) x := by
  exact Near.intermediateOn t.ppos (certified t) H hi ht

end WM.BinaryNear
