import WeightedMatching.Fast.Select

/-! Uniform fourth-power bound, including the numerical tests, the
fallback and the cost of computing the level. No witness of eventual
growth is a parameter of the algorithm. -/
namespace WM.Fast
open Chain
noncomputable section

variable {J : ℕ}

def normal (J L : ℕ) := cost J L + setupFee J L + tests J L

theorem normal_bound (hj : 3≤J) :
    Growth.Bound (depth J) (18*J+180) (normal J) := by
  have hd : 0<depth J := by unfold depth levels; omega
  have hh := (Gate.fee_bound J).add ((pow_bound hd).times 300)
  exact (((cost_bound (J:=J) (by omega)).add (setup_bound hj)).add (hh.plus 500)).cast
    (by unfold depth levels; omega)

theorem uniform (hj : 91≤J) :
    ∃ C : ℕ, ∀ L : ℕ, (charge J L)^4 ≤ C*(2^L)^5 := by
  have h : 3≤J := by omega
  obtain ⟨a,ha⟩ := compare hj (normal_bound h)
  obtain ⟨b,hb⟩ := Gate.eventual h
  let S := ∑ i ∈ Finset.range (a+b), (charge J i)^4
  refine ⟨1+S,fun L => ?_⟩
  by_cases hL : a+b≤L
  · rw [show charge J L = normal J L from if_pos (hb L (by omega))]
    exact (ha L (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  · have hs : (charge J L)^4 ≤ S :=
      Finset.single_le_sum (f:=fun i => (charge J i)^4) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    exact hs.trans ((Nat.le_add_left _ 1).trans (Nat.le_mul_of_pos_right _ (by positivity)))

/-- The feasible simple-graph reduction meets the driver's bound for all sizes. -/
theorem fast (hj : 91≤J) : ∃ C, Driver.Fast (P.reducer J) C := by
  obtain ⟨C,hC⟩ := uniform hj
  let B := C*196608^5
  refine ⟨B,fun G m hs hp s => ?_⟩
  obtain ⟨hr,ht⟩ := spec (J:=J) (by omega) hs hp
  refine ⟨hr,?_⟩
  rw [P.reducer,Machine.Cmd.time_pure]
  apply (Nat.pow_le_pow_left ht 4).trans
  apply (hC _).trans
  apply (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (parameters hp).2 5)).trans
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 4≠0) B)

end
end WM.Fast
