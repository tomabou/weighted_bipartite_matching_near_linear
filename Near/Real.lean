import Near.Cost
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace WM.Near.Cost

/-- Recover the stated real exponent. The m=0 case is included. -/
theorem real {p C m T : ℕ} {ε : ℝ} (h : Cost p C m T)
    (hp : 0 < p) (hε : 1 ≤ (p:ℝ)*ε) :
    (T:ℝ) ≤ ((4*C:ℕ):ℝ) * (1 + (m:ℝ)^(1+ε)) := by
  have hn := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) m) (1+ε)
  by_cases hz : m=0
  · subst m
    have ht := quad hp h
    have hl : T ≤ 4*C := by simp only [zero_add,one_pow,mul_one] at ht; omega
    exact (Nat.cast_le.mpr hl).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  have hu : T^p ≤ (4*C)^p * m^(p+1) := by
    apply le_trans h
    have h₁ := Nat.pow_le_pow_left (show m+1 ≤ 2*m by omega) (p+1)
    rw [mul_pow] at h₁
    apply (Nat.mul_le_mul_left C h₁).trans
    rw [← mul_assoc,mul_comm C,mul_pow]
    apply Nat.mul_le_mul_right
    have h₂ : 2^(p+1) ≤ (4:ℕ)^p := by
      rw [show 4=(2:ℕ)^2 from rfl,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul h₂ (Nat.le_self_pow hp.ne' _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)) (Nat.cast_nonneg (4*C)))
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg m)]
  have hx : (T:ℝ)^p ≤ ((4*C:ℕ):ℝ)^p * (m:ℝ)^(p+1) := by exact_mod_cast hu
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hm (by push_cast; nlinarith)

theorem choose {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ ((4*k:ℕ):ℝ)*ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(4*ε))
  have hd := (div_lt_iff₀ (by positivity : 0 < 4*ε)).mp hk
  have hp : 0 < (k:ℝ) := lt_trans (by positivity) hk
  exact ⟨k,by exact_mod_cast hp,by push_cast; nlinarith⟩

end WM.Near.Cost
