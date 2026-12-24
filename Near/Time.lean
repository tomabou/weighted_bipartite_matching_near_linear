import Near.Common
import Near.Two

/-!
# An explicit family of programs and a uniform operation bound

The two feasibility-preserving passes, sieve, leaf removals, and recovery
are all included in this estimate. The finite exceptional part of the
estimate is a proof constant. It is never looked up by the program.
-/
namespace WM.Near
open Machine Growth
noncomputable section

theorem aux_bound (t : Plan) : Growth.Bound t.D t.D auxFee := by
  have hl := Growth.Bound.log t.D
  have hp := Chain.pow_bound t.Dpos
  have hn := ((((hl.plus 1).times 4).mul hp).times 2)
  have hw := (hl.times 2).plus 4
  have hb := (((hw.plus 1).pow 2).times 3000).mul (hn.plus 1)
  have ht := hb.add (((hl.add hp).plus 1).times 250)
  have he := ((hl.plus 1).times 4000).mul (hp.plus 1)
  have hr := ((hl.plus 1).times 500).mul ((hp.add hp).plus 1)
  exact ((((ht.add he).add hr).add (hp.times 500)).plus 800).cast (by omega)

theorem aux_uniform (t : Plan) :
    ∃ C : ℕ, ∀ L : ℕ, (auxFee L)^t.p ≤ C*(2^L)^(t.p+1) := by
  have h : Growth.Bound t.D t.degree auxFee :=
    (aux_bound t).cast (by unfold Plan.degree; omega)
  obtain ⟨a,ha⟩ := h.compare t.Dpos t.slack
  let S := ∑ i ∈ Finset.range a, (auxFee i)^t.p
  refine ⟨1+S,fun L => ?_⟩
  by_cases hL : a≤L
  · exact (ha L hL).trans (Nat.le_mul_of_pos_left _ (by omega))
  · have hs : (auxFee L)^t.p ≤ S :=
      Finset.single_le_sum (f:=fun i => (auxFee i)^t.p) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    exact hs.trans ((Nat.le_add_left _ 1).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem reduction (t : Plan) : ∃ C, Reduces (P.reduce t) t.p C := by
  obtain ⟨C,h⟩ := uniform t
  refine ⟨C*196608^(t.p+1),fun G hs hp => ?_⟩
  obtain ⟨hr,ht⟩ := spec t hs hp
  exact ⟨hr,(transfer hp (h _)).mono ht⟩

theorem solves (t : Plan) : ∃ C, Minimizes (P.two (P.reduce t)) t.p C := by
  obtain ⟨C,h⟩ := reduction t
  obtain ⟨B,hb⟩ := aux_uniform t
  exact ⟨_,two_spec (B:=B*196608^(t.p+1)) h fun _ hp => transfer hp (hb _)⟩

def program (t : Plan) := P.both (P.two (P.reduce t))

theorem program_spec (t : Plan) :
    ∃ C : ℕ, ∀ (G : Instance ℝ) (s : Memory),
      (∀ u, (program t).observe G.input u = (program t).observe G.input s) ∧
      CorrectAnswers G ((program t).observe G.input s).val ∧
      Cost t.p C G.m ((program t).observe G.input s).time := by
  obtain ⟨C,h⟩ := solves t
  refine ⟨driverFee t.p C,fun G s => ⟨fun u => independent h G u s,?_⟩⟩
  simp only [program,Cmd.observe,Cmd.value]
  exact both_spec h G s

end
end WM.Near
