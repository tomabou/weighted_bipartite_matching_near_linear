import BinaryNear.Dispatch
import Near.Common

/-! The logarithmic factors for all the binary isolation tests leave
the root exponent unchanged. Small cases are charged to the same bound. -/
namespace WM.BinaryNear
open Machine Near
noncomputable section

theorem number_bound (D : ℕ) : Growth.Bound D 0 bound := by
  have h := Growth.Bound.log D
  have ht := ((((h.plus 2).times 2).mul (h.times 2)).plus 1)
  exact (((ht.plus 1).pow 2).times 4).times 2

theorem price_bound (t : Plan) : Growth.Bound t.D t.degree (fun L => price L (normal t L)) := by
  have hl := Growth.Bound.log t.D
  have hb := number_bound t.D
  have hp := Chain.pow_bound t.Dpos
  have hc := normal_bound t
  have h₁ := (((hb.plus 1).pow 2).times 400).plus 250
  have h₂ := hc.add (((hl.plus 1).times 3000).mul (hp.plus 1))
  have h₃ := (h₁.add ((h₂.plus 50).mul (hb.mul hb))).plus 30
  have n := hl.plus 1
  have hj := ((((((n.times 151).plus 120).mul n).plus 20).times 2).add
    ((n.plus 1).times 1500)).plus 500
  have hm := (((hj.plus 150).mul hp).plus 90)
  have hr := (h₃.add hm).plus 40
  have hh := ((((hr.plus 30).bump 7).mul (n.times 3)).add (hp.times 38)).plus 135
  have he := ((n.times 4000).mul (hp.plus 1))
  have hd := ((n.times 500).mul ((hp.add hp).plus 1))
  exact ((((hc.add hh).add ((he.add hd).plus 60)).add (hp.times 290)).plus 500).cast
    (by unfold Plan.degree; omega)

theorem uniform (t : Plan) :
    ∃ C : ℕ, ∀ L : ℕ, (bill t L)^t.p ≤ C*(2^L)^(t.p+1) := by
  have high := ((price_bound t).add (fee_bound t)).plus 40
  obtain ⟨a,ha⟩ := (high.cast (show max t.degree 0 ≤ t.degree by omega)).compare t.Dpos t.slack
  obtain ⟨b,hb⟩ := passes_eventually t
  let S := ∑ i ∈ Finset.range (a+b), (bill t i)^t.p
  refine ⟨1+S,fun L => ?_⟩
  by_cases hL : a+b≤L
  · rw [bill,if_pos (hb L (by omega))]
    exact (ha L (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  · have hs : (bill t L)^t.p ≤ S :=
      Finset.single_le_sum (f:=fun i => (bill t i)^t.p) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    exact hs.trans ((Nat.le_add_left _ 1).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem solves (t : Plan) : ∃ C, Minimizes (P.choose t) t.p C := by
  obtain ⟨C,h⟩ := uniform t
  refine ⟨C*196608^(t.p+1),fun G hs hp => ?_⟩
  obtain ⟨hr,ht⟩ := P.optimal t hs hp
  exact ⟨hr,(Near.transfer hp (h _)).mono ht⟩

def binaryProgram (t : Plan) := Near.P.both (P.choose t)

theorem program_spec (t : Plan) :
    ∃ C : ℕ, ∀ (G : Instance ℝ) (s : Memory),
      (∀ u, (binaryProgram t).observe G.input u = (binaryProgram t).observe G.input s) ∧
      CorrectAnswers G ((binaryProgram t).observe G.input s).val ∧
      Cost t.p C G.m ((binaryProgram t).observe G.input s).time := by
  obtain ⟨C,h⟩ := solves t
  refine ⟨driverFee t.p C,fun G s => ⟨fun u => independent h G u s,?_⟩⟩
  simp only [binaryProgram,Cmd.observe,Cmd.value]
  exact both_spec h G s

end
end WM.BinaryNear
