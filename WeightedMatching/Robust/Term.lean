import WeightedMatching.Robust.Grid

/-! Per-edge inequality behind (34). Keeping the minimum coefficient
outside ρ gives a factor of two in this form. -/
namespace WM.Robust
open Scale Expansion Intervals
noncomputable section

def slope (u t : ℝ) := min u (1/t)
def clipped (a x : ℝ) := min 1 (a* |x|)
def localCost (u t x : ℝ) := slope u t * rho t x

variable {u v t r z Y : ℝ} {S : Finset ℝ} {w : Vec ℝ}

theorem slope_nn (hu : 0 ≤ u) (ht : 0 < t) : 0 ≤ slope u t :=
  le_min hu (by positivity)

theorem slope_order (u : ℝ) (ht : 0 < t) : slope u (2*t) ≤ slope u t :=
  min_le_min le_rfl (one_div_le_one_div_of_le ht (by linarith))

theorem slope_cases (u : ℝ) (ht : 0 < t) :
    slope u (2*t) = slope u t ∨ slope u (2*t)*(2*t) = 1 := by
  by_cases h : u ≤ 1/(2*t)
  · exact .inl (by rw [slope,slope,min_eq_left h,min_eq_left (h.trans
      (one_div_le_one_div_of_le ht (by linarith)))])
  · rw [slope,min_eq_right (le_of_not_ge h),one_div_mul_cancel (by positivity : 2*t ≠ 0)]
    exact .inr rfl

theorem local_nn (hu : 0 ≤ u) (ht : 0 < t) (x : ℝ) : 0 ≤ localCost u t x :=
  mul_nonneg (slope_nn hu ht) (rho_nonneg ht.le _)

theorem clipped_nn (hu : 0 ≤ u) (x : ℝ) : 0 ≤ clipped u x :=
  le_min (by norm_num) (mul_nonneg hu (abs_nonneg _))

theorem local_le (hu : 0 ≤ u) (ht : 0 < t) (x : ℝ) : localCost u t x ≤ clipped u x := by
  have hu' := slope_nn hu ht
  apply le_min
  · apply (mul_le_mul_of_nonneg_left (min_le_left t |x|) hu').trans
    exact (mul_le_mul_of_nonneg_right (min_le_right u (1/t)) ht.le).trans_eq
      (one_div_mul_cancel ht.ne')
  · exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (rho_nonneg ht.le _) hu

/-- If Y is not zero, its size pays for one saturated term. -/
theorem affine (hu : 0 ≤ u) (ht : 0 < t) (hy : Y = 0 ∨ 2*t ≤ |Y|) (z : ℝ) :
    clipped (slope u t) (z-Y) ≤ slope u t * |z| + slope u (2*t)* |Y| := by
  have ha := slope_nn hu ht
  rcases slope_cases u ht with he|he
  · rw [he,← mul_add]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (abs_sub _ _) ha)
  · rcases hy with rfl|hy
    · rw [sub_zero,abs_zero,mul_zero,add_zero]
      exact min_le_right _ _
    · have hb := slope_nn hu (show 0 < 2*t by positivity)
      exact (min_le_left _ _).trans (le_add_of_nonneg_of_le (mul_nonneg ha (abs_nonneg _))
        (he.ge.trans (mul_le_mul_of_nonneg_left hy hb)))

theorem large_cost (hu : 0 ≤ u) (ht : 0 < t) (hz : t ≤ |z|)
    (hy : |Y-(z-r)| < 2*t) :
    clipped (slope u t) (z-Y) ≤ clipped (slope u (2*t)) r + 2*localCost u t z := by
  have ha := slope_nn hu ht
  have hb := slope_nn hu (show 0 < 2*t by positivity)
  rw [localCost,rho,min_eq_left hz]
  rcases slope_cases u ht with he|he
  · rw [he]
    unfold clipped
    rcases le_total 1 (slope u t * |r|) with hs|hs
    · rw [min_eq_left hs]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right hs]
      have h : |z-Y| ≤ |r|+2*t := by
        rw [show z-Y=r-(Y-(z-r)) by ring]
        exact (abs_sub _ _).trans (add_le_add le_rfl hy.le)
      exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left h ha).trans_eq (by ring))
  · have hh := mul_le_mul_of_nonneg_right (slope_order u ht) (by positivity : 0 ≤ 2*t)
    exact (min_le_left _ _).trans (le_add_of_nonneg_of_le (clipped_nn hb r) (by linarith only [hh,he]))

theorem term_bound (hu : 0 ≤ u) (ht : 0 < t) (hw : Exact S (2*t) w)
    (F : Vec ℝ) (h₁ : ∀ ξ ∈ S, F ξ = 0 ∨ 2*t ≤ |F ξ|)
    (h₂ : ∀ ξ ∈ S, |F ξ - (z-r)| < 2*t)
    (h₃ : area S w (fun ξ => |F ξ|) = 2*t* |z-r|) :
    area S w (fun ξ => clipped (slope u t) (z-F ξ)) ≤
      2*t*(clipped (slope u (2*t)) r + 2*localCost u t z) := by
  have ha := slope_nn hu ht
  have hb := slope_nn hu (show 0 < 2*t by positivity)
  rcases le_total t |z| with hz | hz
  · rw [← area_const hw]
    exact area_mono hw (fun ξ hξ => large_cost hu ht hz (h₂ ξ hξ))
  rcases le_total 1 (slope u (2*t)* |r|) with hr|hr
  · rw [← area_const hw,show clipped (slope u (2*t)) r = 1 from min_eq_left hr]
    exact area_mono hw (fun _ _ => (min_le_left _ _).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (local_nn hu ht _))))
  apply (area_mono hw (fun ξ hξ => affine hu ht (h₁ ξ hξ) z)).trans
  rw [area_add,area_const hw,area_mul S w (fun ξ => |F ξ|),h₃,
    clipped,min_eq_right hr,localCost,rho,min_eq_right hz]
  have hbz := mul_le_mul_of_nonneg_right (slope_order u ht) (abs_nonneg z)
  have hzr := mul_le_mul_of_nonneg_left (abs_sub z r) hb
  rw [show slope u (2*t) * (2*t* |z-r|) = 2*t*(slope u (2*t)* |z-r|) by ring,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hbz,hzr]) (by positivity)

end
end WM.Robust
