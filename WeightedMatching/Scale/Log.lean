import WeightedMatching.Scale.Constants
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The clipped logarithm in (8). All uses of logarithms are in the
analysis. No machine instruction evaluates a logarithm. -/
namespace WM.Scale
noncomputable section

def tangent (z t : ℝ) : ℝ := Real.log z + (t - z) / z
def potential (t : ℝ) : ℝ := tangent (floorVal t) t

variable {t r z : ℝ}

@[simp] theorem potential_one : potential 1 = 0 := by
  norm_num [potential,tangent,floorVal,max_def]

theorem tangent_bound (hz : 1/4 ≤ z) (t : ℝ) : potential t ≤ tangent z t := by
  have hp : 0 < z := by linarith
  have ha := floorVal_pos t
  have hl := Real.log_le_sub_one_of_pos (div_pos ha hp)
  rw [Real.log_div ha.ne' hp.ne'] at hl
  have hs : (t - floorVal t) / floorVal t ≤ (t - floorVal t) / z := by
    by_cases he : t ≤ 1/4
    · rw [floorVal, max_eq_right he]
      rw [div_eq_mul_one_div, div_eq_mul_one_div (t - 1/4) z]
      exact mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le (by norm_num) hz)
        (sub_nonpos.mpr he)
    · rw [floorVal, max_eq_left (le_of_not_ge he), sub_self, zero_div, zero_div]
  have heq : (t-z)/z = (t - floorVal t)/z + floorVal t / z - 1 := by
    field_simp
    ring
  unfold potential tangent
  rw [heq]
  linarith

theorem potential_minus (t : ℝ) : potential t - t ≤ -1 := by
  have h := tangent_bound (show (1/4 : ℝ) ≤ 1 by norm_num) t
  rw [tangent, Real.log_one, div_one] at h
  linarith

theorem potential_le (t : ℝ) : potential t ≤ Real.log (floorVal t) :=
  add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left t (1/4))) (floorVal_pos _).le)

/-- Lipschitz control of the reciprocal, only at the scale of a small step. -/
theorem slope_error (h : slope t * |r| ≤ 1/2) :
    |slope (t + r) - slope t| ≤ 2 * |r| * (slope t)^2 := by
  let a := floorVal t
  let b := floorVal (t+r)
  have ha : 0 < a := floorVal_pos _
  have hb : 0 < b := floorVal_pos _
  have hdiff : |a - b| ≤ |r| := by
    simpa [a,b,floorVal,abs_sub_comm] using abs_max_sub_max_le_abs t (t+r) (1/4:ℝ)
  have hs : |r| ≤ a/2 := by
    change 1 / a * |r| ≤ 1/2 at h
    rw [one_div, inv_mul_eq_div] at h
    linarith [(div_le_iff₀ ha).mp h]
  have hs' : a ≤ 2*b := by linarith [(le_abs_self _).trans hdiff]
  change |1 / b - 1 / a| ≤ 2 * |r| * (1 / a)^2
  rw [show 1 / b - 1 / a = (a-b)/(a*b) by field_simp, abs_div,
    abs_of_pos (mul_pos ha hb)]
  apply le_trans (div_le_div_of_nonneg_right hdiff (mul_pos ha hb).le)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hs' (abs_nonneg r)]

theorem potential_step (h : slope t * |r| ≤ 1/2) :
    potential t + slope t * r - 2 * (slope t * |r|)^2 ≤ potential (t+r) := by
  have ht := tangent_bound (floorVal_ge (t+r)) t
  have hr := mul_le_mul_of_nonneg_right (slope_error h) (abs_nonneg r)
  rw [← abs_mul] at hr
  have hl := (abs_le.mp hr).1
  rw [show 2 * |r| * slope t ^ 2 * |r| = 2 * (slope t * |r|)^2 by ring] at hl
  have heq : potential (t+r) = tangent (floorVal (t+r)) t + slope (t+r) * r := by
    unfold potential tangent slope
    ring
  rw [heq]
  linarith only [ht, hl]

theorem potential_upper {M : ℝ} {L : ℕ} (hl : 16 ≤ L) (hm : M = 2^L)
    (ht : t ≤ 5*M^4) : potential t ≤ 7 * (L:ℝ) := by
  have hm1 : 1 ≤ M := hm.symm ▸ one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hm4 : 1 ≤ M^4 := one_le_pow₀ hm1
  apply (potential_le _).trans
  apply (Real.log_le_log (floorVal_pos t) (show floorVal t ≤ 5*M^4 from
    max_le ht (by linarith))).trans
  rw [Real.log_mul (by norm_num) (by linarith : M^4 ≠ 0), Real.log_pow, hm, Real.log_pow]
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ))
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  have hl' : (16:ℝ) ≤ L := by exact_mod_cast hl
  norm_num
  nlinarith

end
end WM.Scale
