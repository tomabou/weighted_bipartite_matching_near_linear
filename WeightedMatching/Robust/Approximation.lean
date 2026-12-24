import WeightedMatching.Robust.Copy

/-! Cost of rounding the copy counts is charged once per original
edge, in the normalized loss. The additive term is at most k. -/
namespace WM.Robust
open Scale Lift Expansion
noncomputable section

variable {ι V : Type}

def mult (N k : ℕ) (u : Vec ι) (t : ℝ) (e : ι) :=
  copies (Robust.slope (u e) t * t) ((k:ℝ)/N) (N/k+1)

variable {G : Net ι V} {N k : ℕ} {A t u : ℝ}

theorem mult_spec (hk : 0 < k) (hn : k ≤ N) (ht : 0 < t)
    {u : Vec ι} {e : ι} (hu : 0 ≤ u e) :
    mult N k u t e ≤ N/k+1 ∧
    Robust.slope (u e) t * t ≤ (mult N k u t e : ℝ) * (k/N) ∧
    (mult N k u t e : ℝ) * (k/N) ≤ Robust.slope (u e) t * t + k/(N:ℝ) := by
  have hs := slope_nn hu ht
  refine copies_spec (mul_nonneg hs ht.le) (by positivity) (le_trans ?_ (enough hk hn))
  exact (mul_le_mul_of_nonneg_right (min_le_right _ (1/t)) ht.le).trans_eq
    (one_div_mul_cancel ht.ne')

theorem copied_bound (G : Net ι V) (hc : G.E.card ≤ N) (hk : 0 < k) (hn : k ≤ N)
    (ht : 0 < t) {u : Vec ι} (hu : ∀ e ∈ G.E, 0 ≤ u e) (p : Vec V) :
    U G u t p ≤ ((k:ℝ)/N/t) * err (repeatNet G (mult N k u t)) t p ∧
    ((k:ℝ)/N/t) * err (repeatNet G (mult N k u t)) t p ≤ U G u t p + k := by
  let r := mult N k u t
  let ν := (k:ℝ)/N
  have hν : 0 ≤ ν := by unfold ν; positivity
  have hN : (0:ℝ) < N := by exact_mod_cast hk.trans_le hn
  have hν' : (G.E.card:ℝ)*ν ≤ k := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hν).trans_eq
    (mul_div_cancel₀ _ hN.ne')
  rw [copied_error,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro e he
    rw [localCost,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (rho_nonneg ht.le _)
    rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm ν]
    exact (mult_spec hk hn ht (u := u) (hu e he)).2.1
  · apply le_trans _ (add_le_add le_rfl hν')
    rw [U,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e he
    have hb := (mult_spec hk hn ht (u := u) (hu e he)).2.2
    rw [localCost,← mul_assoc,div_mul_eq_mul_div,mul_comm ν]
    apply (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hb ht.le) (rho_nonneg ht.le _)).trans
    rw [add_div,mul_div_cancel_right₀ _ ht.ne',add_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (min_le_left t _)
      (div_nonneg hν ht.le)).trans_eq (div_mul_cancel₀ ν ht.ne'))

theorem common_approx {p : Vec V} {u : Vec ι}
    (hc : G.E.card ≤ N) (hk : 0 < k) (hn : k ≤ N)
    (ht : 0 < t) (hu : ∀ e ∈ G.E, 0 ≤ u e) (ha : 0 ≤ A)
    (hp : approximation (repeatNet G (mult N k u t)) A p) (y : Vec V) :
    U G u t p ≤ A * (finishCost G u y + k) := by
  have h₁ := (copied_bound G hc hk hn ht hu p).1
  have h₂ := (copied_bound G hc hk hn ht hu y).2
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_left (hp y t ht) (by positivity : 0 ≤ (k:ℝ)/N/t)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h₂.trans (add_le_add (U_le hu ht _) le_rfl)) ha

end
end WM.Robust
