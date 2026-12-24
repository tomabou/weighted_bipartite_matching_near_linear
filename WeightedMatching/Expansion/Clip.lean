import WeightedMatching.Expansion.Coarea

/-! Clipped errors ρ and the contraction of a price difference
towards a weighted median. -/
namespace WM.Expansion
open Scale Lift
noncomputable section

def rho (t x : ℝ) := min t |x|
def clip (t x : ℝ) := max (-t) (min t x)

variable {t x y m : ℝ}

theorem rho_nonneg (ht : 0 ≤ t) (x : ℝ) : 0 ≤ rho t x :=
  le_min ht (abs_nonneg _)

theorem rho_add (ht : 0 ≤ t) (x y : ℝ) : rho t (x+y) ≤ rho t x + rho t y := by
  by_cases hx : t ≤ |x|
  · exact (min_le_left _ _).trans (le_add_of_le_of_nonneg (min_eq_left hx).ge (rho_nonneg ht y))
  by_cases hy : t ≤ |y|
  · exact (min_le_left _ _).trans (le_add_of_nonneg_of_le (rho_nonneg ht x) (min_eq_left hy).ge)
  rw [rho,rho,rho,min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hy)]
  exact (min_le_right _ _).trans (abs_add_le _ _)

theorem rho_neg (t x : ℝ) : rho t (-x) = rho t x := by simp [rho]
theorem rho_sub (ht : 0 ≤ t) (x y : ℝ) : rho t (x-y) ≤ rho t x + rho t y := by
  rw [sub_eq_add_neg]
  exact (rho_add ht x _).trans_eq (by rw [rho_neg])

theorem clip_bound (ht : 0 ≤ t) (x : ℝ) : |clip t x| ≤ t :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_abs (ht : 0 ≤ t) (x : ℝ) : |clip t x| = rho t x := by
  simp only [clip,rho,min_def,max_def,abs_eq_max_neg]
  split_ifs <;> linarith

theorem clip_mono (t : ℝ) (h : x ≤ y) : clip t x ≤ clip t y :=
  max_le_max le_rfl (min_le_min le_rfl h)

theorem clip_lip (t : ℝ) (h : x ≤ y) : clip t y - clip t x ≤ y-x := by
  simp only [clip,max_def,min_def]; split_ifs <;> linarith

theorem clip_segment (t x y : ℝ) :
    |x-y| = |clip t x - clip t y| + |x-y - (clip t x - clip t y)| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (clip_mono t h)),
      abs_of_nonpos (by linarith only [clip_lip t h] : x-y - (clip t x - clip t y) ≤ 0)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (clip_mono t h)),
      abs_of_nonneg (by linarith only [clip_lip t h] : 0 ≤ x-y - (clip t x - clip t y))]
    ring

theorem clip_zero (ht : 0 ≤ t) : clip t 0 = 0 := by simp [clip,ht]

theorem decrease {s u : ℝ} (hs : |s| = |u| + |s-u|) (hu : |u| ≤ 2*t) (r : ℝ) :
    |u| ≤ (|r-s| - |r-s+u|) + 4 * rho t r := by
  unfold rho
  rcases le_total t |r| with h|h
  · rw [min_eq_left h]
    linarith only [hu,abs_add_le (r-s) u]
  · rw [min_eq_right h]
    have hlo : |s| ≤ |r| + |r-s| := by simpa using abs_sub r (r-s)
    have hhi : |r-s+u| ≤ |r| + |s-u| := by
      rw [show r-s+u = r-(s-u) by ring]; exact abs_sub _ _
    linarith only [hlo,hhi,hs,abs_nonneg r]

variable {V : Type} {X : Finset V} {μ z : Vec V}

theorem clip_median (ht : 0 ≤ t) (hp : ∀ v ∈ X, 0 ≤ μ v) (hm : Median X μ z m) :
    Median X μ (fun v => clip t (z v - m)) 0 := by
  constructor
  · apply hm.lower.sub hp (Finset.filter_subset _ _)
    intro v hv
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨h,lt_of_not_ge fun hn => ?_⟩
    exact h'.not_ge ((clip_zero ht).symm.le.trans (clip_mono t (sub_nonneg.mpr hn)))
  · apply hm.upper.sub hp (Finset.filter_subset _ _)
    intro v hv
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨h,lt_of_not_ge fun hn => ?_⟩
    exact h'.not_ge ((clip_mono t (sub_nonpos.mpr hn)).trans (clip_zero ht).le)

end
end WM.Expansion
