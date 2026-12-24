import WeightedMatching.Scale.Basic

namespace WM.Scale
open Finset
noncomputable section

variable {M K : ℝ} {ι P : Type} {G : System ι P}
variable {S : State ι}

theorem floorVal_ge (t : ℝ) : 1/4 ≤ floorVal t := le_max_right _ _
theorem floorVal_pos (t : ℝ) : 0 < floorVal t := lt_of_lt_of_le (by norm_num) (floorVal_ge t)
theorem slope_pos (t : ℝ) : 0 < slope t := one_div_pos.mpr (floorVal_pos _)
theorem slope_le (t : ℝ) : slope t ≤ 4 := by
  have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/4) (floorVal_ge t)
  norm_num [slope] at *
  exact this

theorem slope_mul (t : ℝ) : slope t * floorVal t = 1 :=
  one_div_mul_cancel (floorVal_pos _).ne'

theorem delta_pos (hk : 1 ≤ K) : 0 < delta K := by
  have : 0 < K := by linarith
  unfold delta
  positivity

theorem delta_le (hk : 1 ≤ K) : delta K ≤ 1/16 := by
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith

theorem eps_pos (hk : 1 ≤ K) : 0 < eps K := div_pos (delta_pos hk) (by norm_num)
theorem eps_le (hk : 1 ≤ K) : eps K ≤ 1/128 := by
  unfold eps
  linarith [delta_le hk]

theorem eta_pos (hk : 1 ≤ K) : 0 < eta K := div_pos (delta_pos hk) (by norm_num)
theorem eta_le (hk : 1 ≤ K) : eta K ≤ 1/1024 := by
  unfold eta
  linarith [delta_le hk]

theorem loss_limit (hk : 1 ≤ K) : K * delta K ≤ 1/16 := by
  have hp : 0 < K := by linarith
  unfold delta
  field_simp
  nlinarith

/-- The scale branch of (11), with the final division cleared. -/
theorem coefficient_lower (hk : 1 ≤ K) :
    (7/8 * delta K + eps K + K * delta K) * K ≤ 1 - K * delta K := by
  have hp : 0 < K := by linarith
  unfold eps delta
  field_simp
  nlinarith

theorem scale_gain {s g a : ℝ} (hk : 1 ≤ K) (hg : 0 ≤ g)
    (hub : g ≤ K * s) (hl : |a| ≤ K * delta K * (s + g)) :
    7/8 * delta K * g ≤ s - a - eps K * g := by
  have hc : 0 ≤ 1 - K * delta K := by linarith [loss_limit hk]
  have h := mul_le_mul_of_nonneg_left hub hc
  have h' := mul_le_mul_of_nonneg_right (coefficient_lower hk) hg
  have hpk : 0 < K := by linarith
  have h'' : (7/8 * delta K + eps K + K * delta K) * g ≤ (1 - K * delta K) * s := by
    apply le_of_mul_le_mul_left _ hpk
    linarith only [h, h']
  linarith only [h'', (le_abs_self a).trans hl]

/-- One update can spend at most a quarter of eta * delta on rounding. -/
theorem tolerance_small (hm : 65536 ≤ M) (hk : 1 ≤ K) (hkm : K ≤ M) :
    5 * tol M ≤ eta K * delta K / 4 := by
  have hm1 : 1 ≤ M := by linarith
  have hmp : 0 < M := by linarith
  have hkp : 0 < K := by linarith
  have h1 : (65536:ℝ)^2 ≤ M^36 :=
    (pow_le_pow_left₀ (by norm_num) hm 2).trans (pow_le_pow_right₀ hm1 (by norm_num))
  have h2 : K^4 ≤ M^4 := pow_le_pow_left₀ hkp.le hkm 4
  unfold tol eta delta
  field_simp
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ M^4)
  linarith only [h3, h2, show (0:ℝ) ≤ M^4 by positivity]

theorem scaled_err (hm : 65536 ≤ M) (hk : 1 ≤ K) (hkm : K ≤ M) :
    (1 + eps K) * eta K + 4 * tol M ≤ 2 * eta K := by
  have h := tolerance_small hm hk hkm
  have h1 := mul_le_mul_of_nonneg_right (eps_le hk) (eta_pos hk).le
  have h2 := mul_le_mul_of_nonneg_left (delta_le hk) (eta_pos hk).le
  linarith only [h,h1,h2,eta_pos hk]

theorem progress_lower (hm : 65536 ≤ M) (hk : 1 ≤ K) (hkm : K ≤ M) :
    eta K * delta K / 2 ≤ 7/8 * eta K * delta K - 5 * tol M - 2 * (2 * eta K)^2 := by
  have h := tolerance_small hm hk hkm
  unfold eta at *
  linarith only [h]

theorem Valid.pos (v : Valid G M K S) (hm : 0 < M) : ∀ e ∈ S.live, 0 < S.w e :=
  fun _ he => lt_of_lt_of_le (by positivity) (v.lower _ he)

theorem Valid.nonneg (v : Valid G M K S) (hm : 0 < M) : ∀ e ∈ S.live, 0 ≤ S.w e :=
  fun _ he => (v.pos hm _ he).le

theorem Valid.begin (G : System ι P) (hm : 1 ≤ M) (hk : 1 ≤ K) :
    Valid G M K (State.start G) := by
  refine ⟨Subset.rfl, ?_, ?_, ?_⟩
  · intro e _
    norm_num [State.start, State.u, slope, floorVal, max_def]
    exact (eps_pos hk).le
  · intro e _
    change 1 / (2*M^4) ≤ 1
    have hb : 1 ≤ M^4 := one_le_pow₀ hm
    exact (div_le_iff₀ (by linarith : 0 < 2*M^4)).mpr (by linarith)
  · intro _ _
    norm_num [State.start]

theorem Valid.before (v : Valid G M K S) (hm : 0 < M) (hk : 1 ≤ K)
    {e : ι} (he : e ∈ S.live) : S.s e ≤ 3 * M^4 := by
  have hw : (2/3:ℝ) * S.w e ≤ slope (S.s e) := by
    have hε := mul_le_mul_of_nonneg_right (eps_le hk) (v.nonneg hm e he)
    have hu := (abs_le.mp (v.rel e he)).1
    change -(eps K * S.w e) ≤ slope (S.s e) - S.w e at hu
    linarith [v.pos hm e he]
  have hl := (div_le_iff₀ (by positivity : 0 < 2*M^4)).mp (v.lower _ he)
  have hb : 1 ≤ slope (S.s e) * (3*M^4) := by
    linarith only [hl, mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ M^4)]
  apply (le_max_left (S.s e) (1/4)).trans
  apply le_of_mul_le_mul_left _ (slope_pos (S.s e))
  rw [show max (S.s e) (1 / 4 : ℝ) = floorVal (S.s e) from rfl, slope_mul]
  exact hb

end
end WM.Scale
