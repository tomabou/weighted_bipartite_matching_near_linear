import WeightedMatching.Circulation.Digit

/-! From the integer residual tables to an exact real minimizer.
The proof is valid with loops and parallel arcs. -/
namespace WM.Circ
open Scale Lift Expansion
noncomputable section

def net (E : G) : Net I ℕ := ⟨E.toFinset,D,fun e => e.2,fun e => wt e.1⟩
def flow (n : ℕ) (C : Table) : Vec I := fun e => amount n C e / 2

variable {n : ℕ} {E : G} {s : State ℝ} {e : I}

theorem Correct.flows (h : Correct n E s Prod.snd) (he : e ∈ E) :
    |flow n s.1 e| ≤ (e.2:ℝ) ∧
      flow n s.1 e * red n s.2 e = (e.2:ℝ) * |red n s.2 e| := by
  have hc : ((caps n s.1 e).1:ℝ) + (caps n s.1 e).2 = 2*e.2 := by
    exact_mod_cast h.cap e he
  have hr := h.dual (e,true) he
  have hl := h.dual (e,false) he
  simp only [left,gain,if_true,Bool.false_eq_true,if_false] at hr hl
  have hnp : (0:ℝ) ≤ (caps n s.1 e).1 := by positivity
  have hnn : (0:ℝ) ≤ (caps n s.1 e).2 := by positivity
  constructor
  · rw [flow,amount,abs_le]; constructor <;> linarith
  rcases lt_trichotomy (red n s.2 e) 0 with hn|hz|hp
  · have h0 : (caps n s.1 e).2 = 0 := Nat.eq_zero_of_not_pos fun ha => by linarith [hl ha]
    have hq : flow n s.1 e = -(e.2:ℝ) := by
      unfold flow amount
      rw [h0,Nat.cast_zero] at hc ⊢; linarith
    rw [hq,abs_of_neg hn]; ring
  · rw [hz,abs_zero,mul_zero,mul_zero]
  · have h0 : (caps n s.1 e).1 = 0 := Nat.eq_zero_of_not_pos fun ha => hp.not_ge (hr ha)
    have hq : flow n s.1 e = e.2 := by
      unfold flow amount
      rw [h0,Nat.cast_zero] at hc ⊢; linarith
    rw [hq,abs_of_pos hp]

theorem Correct.independent (h : Correct n E s Prod.snd) (z : Vec ℕ) :
    dot E.toFinset (flow n s.1) ((net E).res z) = dot E.toFinset (flow n s.1) (net E).c := by
  have hz : dot E.toFinset (flow n s.1) (D.B z) = 0 := by
    have hb := h.balance z
    calc
      _ = flux n E s.1 z / 2 := by
        unfold flux flow dot
        rw [div_eq_mul_inv,Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hb,zero_div]
  unfold Net.res; rw [dot_sub_right]
  exact sub_eq_self.mpr hz

theorem Correct.price (h : Correct n E s Prod.snd) :
    Optimal (net E) (val n s.2) := by
  intro z
  have hp : (net E).R (val n s.2) = dot E.toFinset (flow n s.1) ((net E).res (val n s.2)) :=
    Finset.sum_congr rfl fun _ he => (h.flows (List.mem_toFinset.mp he)).2.symm
  rw [hp,h.independent,← h.independent z]
  apply Finset.sum_le_sum
  intro e he
  have hb := (h.flows (List.mem_toFinset.mp he)).1
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))

theorem optimal_price (h : Fit n E) : Optimal (net E) (val n (run n E).2) :=
  (run_correct h).price

end
end WM.Circ
