import WeightedMatching.Round.Grid
import WeightedMatching.Scale.Barrier

/-! Reset and retention of the dyadic weights (§5.4). -/
namespace WM.Round
open Scale

def coefficient {W : Type} [Field W] [LinearOrder W] (L : ℕ) (s : W) :=
  floorGrid (1 / (if decide (s ≤ 1/4) then 1/4 else s)) 8 (3+30*L)

noncomputable section
variable {ι P : Type} {G : System ι P} {L M K : ℕ} {s t w : ℝ}

theorem width30 (b : Setup G L M K) : (8:ℝ)/2^(3+30*L) = 1/(M:ℝ)^30 := by
  rw [b.sizeR,Nat.mul_comm 30 L,pow_add,pow_mul]
  field_simp
  norm_num

theorem coefficient_spec (b : Setup G L M K) (s : ℝ) :
    coefficient L s ≤ slope s ∧ slope s < coefficient L s + 1/(M:ℝ)^30 ∧
      ∃ i : ℕ, coefficient L s = i*(1/(M:ℝ)^30) := by
  have he : coefficient L s = floorGrid (slope s) 8 (3+30*L) := by
    simp only [coefficient,slope,floorVal,max_def,decide_eq_true_eq]
  rw [he,← width30 b]
  exact grid_spec (slope_pos s).le (by linarith [slope_le s]) _

theorem width_eps (b : Setup G L M K) : 1/(M:ℝ)^26 ≤ eta K := by
  have hm : (1:ℝ) ≤ M := by linarith [b.largeR]
  have hm' := b.pos
  have hk : (0:ℝ) < K := by linarith [b.oneR]
  have ha : (1024:ℝ) ≤ (M:ℝ)^24 :=
    (show (1024:ℝ) ≤ M by linarith [b.largeR]).trans (le_self_pow₀ hm (by norm_num))
  have hb := mul_le_mul (pow_le_pow_left₀ hk.le b.capR 2) ha (by norm_num) (by positivity)
  unfold eta delta
  field_simp
  linarith only [hb]

structure Reset (M K a w : ℝ) : Prop where
  lower : 1/(2*M^4) ≤ w
  upper : w ≤ 5
  tight : |w*floorVal a - 1| ≤ eta K

theorem coefficient_reset (b : Setup G L M K) (hs : s ≤ (M:ℝ)^4) :
    Reset M K s (coefficient L s) := by
  obtain ⟨hl,hu,i,hi⟩ := coefficient_spec b s
  have hm := b.pos
  have hp := floorVal_pos s
  have hw : 0 ≤ coefficient L s := by rw [hi]; positivity
  have hf : floorVal s ≤ (M:ℝ)^4 :=
    max_le hs (by linarith [one_le_pow₀ (n := 4) (show (1:ℝ) ≤ M by linarith [b.largeR])])
  have hlo : coefficient L s * floorVal s ≤ 1 :=
    (mul_le_mul_of_nonneg_right hl hp.le).trans_eq (slope_mul s)
  have hh := mul_le_mul_of_nonneg_right hu.le hp.le
  rw [slope_mul,add_mul] at hh
  have hr : 1/(M:ℝ)^30 * floorVal s ≤ eta K := by
    apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 1/(M:ℝ)^30)).trans
    rw [show 1/(M:ℝ)^30 * M^4 = 1/(M:ℝ)^26 by field_simp]
    exact width_eps b
  refine ⟨?_,hl.trans ((slope_le s).trans (by norm_num)),abs_le.mpr ⟨by linarith,
    by linarith [eta_pos b.oneR]⟩⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*M^4)).mpr
  linarith only [hh,hr,eta_le b.oneR,mul_le_mul_of_nonneg_left hf hw]

theorem floor_diff (s t : ℝ) : |floorVal s - floorVal t| ≤ |s-t| := by
  unfold floorVal
  simp only [max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (s-t), neg_le_abs (s-t)]

theorem Reset.rel {M K : ℝ} (r : Reset M K s w) (hm : 0 < M) (hk : 1 ≤ K)
    (h : w * |t-s| ≤ eta K) : |slope t-w| ≤ eps K * w := by
  have hw : 0 ≤ w := le_trans (by positivity) r.lower
  have hh := (mul_le_mul_of_nonneg_left (floor_diff t s) hw).trans h
  have hd : |w*floorVal t-w*floorVal s| ≤ eta K := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    exact hh
  have he : |1-w*floorVal t| ≤ eps K / 2 := by
    have h₁ := abs_le.mp hd
    have h₂ := abs_le.mp r.tight
    unfold eps
    unfold eta at h₁ h₂
    rw [abs_le]
    constructor <;> linarith [delta_pos hk]
  apply le_of_mul_le_mul_right _ (floorVal_pos t)
  rw [← abs_of_pos (floorVal_pos t)]
  rw [← abs_mul, abs_of_pos (floorVal_pos t), sub_mul,slope_mul, mul_assoc]
  apply he.trans
  have hlow := (abs_le.mp he).2
  exact (show eps K / 2 = eps K * (1/2) by ring).le.trans
    (mul_le_mul_of_nonneg_left (by linarith [eps_le hk]) (eps_pos hk).le)

theorem Reset.initial {M K : ℝ} (hm : 1 ≤ M) (hk : 1 ≤ K) : Reset M K 1 1 := by
  refine ⟨?_,by norm_num,?_⟩
  · have := one_le_pow₀ (n := 4) hm
    exact (div_le_iff₀ (by linarith : 0 < 2*M^4)).mpr (by linarith)
  · norm_num [floorVal,max_def]
    exact (eta_pos hk).le

end
end WM.Round
