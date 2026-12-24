import WeightedMatching.Protect.Round

/-! Range invariant for the bounded grid search. It is independent of
the magnitudes of the original costs. -/
namespace WM.Protect
open Scale Robust Lift Expansion Machine Trie Tree
noncomputable section

def initial (M T : ℝ) := M^5*T
def Safe (M θ T : ℝ) := 0 < θ ∧ θ/M^7 ≤ T

variable {M T θ t a b : ℝ} {j i L n : ℕ}

theorem safe_trial {θ : ℝ} (h : 0 < θ) (M : ℝ) (hm : 0 < M) (i : ℕ) :
    Safe M θ (trial M θ i) := by
  exact ⟨h,le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))⟩

theorem Safe.pos (h : Safe M θ T) (hm : 0 < M) : 0 < T := by
  have := h.1
  exact lt_of_lt_of_le (by positivity) h.2

theorem Safe.first (h : Safe M θ T) (hm : 0 < M) : M^2*θ ≤ M^4*initial M T := by
  have hh := (div_le_iff₀ (by positivity : 0 < M^7)).mp h.2
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ M^2)).trans_eq (by unfold initial; ring)

theorem Safe.grid (h : Safe M θ T) (hm : M = 2^L) (hn : 12*L+3 ≤ n)
    (hj : j ≤ 8*L) (ht : 0 < t) (he : 2^j*t = initial M T)
    (ha : |a|+2*t ≤ M^2*θ+2*initial M T) (hb : |b| ≤ M^2*θ) :
    |a-b| < 2^n*t := by
  have h₀ : 0 < M := by rw [hm]; positivity
  have h₁ : 1 ≤ M := by rw [hm]; exact one_le_pow₀ (by norm_num)
  have hy := h.first h₀
  have hw : initial M T ≤ M^4*initial M T :=
    le_mul_of_one_le_left (by rw [← he]; positivity) (one_le_pow₀ h₁)
  have hz : |a-b| < 4*M^4*initial M T := by
    linarith only [abs_sub a b,ha,hb,hy,hw,ht]
  apply hz.trans_le
  rw [← he,hm,← pow_mul,show (4:ℝ) = 2^2 by norm_num,← pow_add,← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) ht.le

theorem Safe.last (h : M = 2^L) (he : 2^(8*L)*t = initial M T) :
    t = T/M^3 := by
  have hm : 0 < M := by rw [h]; positivity
  rw [mul_comm 8,pow_mul,← h,initial,show M^8=M^5*M^3 by ring,mul_assoc] at he
  exact (eq_div_iff (by positivity : M^3 ≠ 0)).mpr
    ((mul_comm _ _).trans (mul_left_cancel₀ (by positivity : M^5 ≠ 0) he))

theorem move_limit (hm : |b-a| ≤ 2*t) (hp : |a|+2*(2*t) ≤ M^2*θ+2*initial M T) :
    |b| + 2*t ≤ M^2*θ+2*initial M T := by
  have hb : |b| ≤ |b-a| + |a| := by simpa using abs_add_le (b-a) a
  linarith

end
end WM.Protect
