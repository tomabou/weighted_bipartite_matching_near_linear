import BitBound.Window
import Mathlib.Tactic.FieldSimp
namespace WM.Bits
variable {w : Window} {i j k : ℕ} {x y : ℝ}

def Step (w : Window) (r : ℕ) (x : ℝ) :=
  ∃ v, Later w v ∧ v.t≤w.t+1 ∧ Fits v r x

theorem Fits.now (h : Fits w i x) : Step w i x := ⟨w,.refl _,Nat.le_succ _,h⟩

theorem Fits.add_mag (a : Fits w i x) (b : Fits w i y) :
    |x| + |y| ≤ 2 ^ size w.tick.t i := by
  apply (add_le_add a.mag b.mag).trans
  rw [← mul_two,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (size.step ..)

theorem Fits.add (a : Fits w i x) (b : Fits w i y) : Step w i (x+y) := by
  obtain ⟨c,hc⟩ := a.grid
  obtain ⟨d,hd⟩ := b.grid
  refine ⟨_,w.later,le_rfl, (abs_add_le ..).trans (a.add_mag b), c+d,?_⟩
  change (x+y)*(w.d i:ℝ)=_
  rw [add_mul,hc,hd,Int.cast_add]

theorem Fits.sub (a : Fits w i x) (b : Fits w i y) : Step w i (x-y) := by
  obtain ⟨c,hc⟩ := a.grid
  obtain ⟨d,hd⟩ := b.grid
  refine ⟨_,w.later,le_rfl, (abs_sub ..).trans (a.add_mag b), c-d,?_⟩
  change (x-y)*(w.d i:ℝ)=_
  rw [sub_mul,hc,hd,Int.cast_sub]

/-- One argument can be at the current rank. The other argument has
a smaller description, so the upper levels can absorb its denominator. -/
theorem Fits.scale (a : Fits w j x) (h : i<j)
    (hm : |y| ≤ 2^size w.t i) (hk : 0<k) (hb : k≤2^(2*size w.t i)) (hg : Grid k y) :
    Step w j (x*y) := by
  let v := w.refine i k hk hb
  refine ⟨v,Window.refinement hk hb,le_rfl,?_,?_⟩
  · rw [abs_mul]
    apply (mul_le_mul a.mag hm (abs_nonneg _) (by positivity)).trans
    rw [← pow_add]
    have := size.gap w.t h
    exact pow_le_pow_right₀ (by norm_num) (show _ ≤ size (w.t+1) j by omega)
  · obtain ⟨c,hc⟩ := a.grid
    obtain ⟨d,hd⟩ := hg
    refine ⟨c*d,?_⟩
    rw [show v.d j=w.d j*k from if_pos h,Nat.cast_mul,Int.cast_mul,← hc,← hd]
    ring

theorem Fits.mul (a : Fits w j x) (b : Fits w i y) (h : i<j) : Step w j (x*y) :=
  a.scale h b.mag (w.pos i)
    ((w.small i).trans (Nat.pow_le_pow_right (by decide) (by omega))) b.grid

theorem Fits.inverse (b : Fits w i y) (hy : y ≠ 0) :
    |y⁻¹| ≤ 2^size w.t i ∧ ∃ k, 0<k ∧ k≤2^(2*size w.t i) ∧ Grid k y⁻¹ := by
  obtain ⟨z,hz⟩ := b.grid
  have hd : (0:ℝ)<w.d i := by exact_mod_cast w.pos i
  have hn : z ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at hz
    exact mul_ne_zero hy hd.ne' hz
  have he : (z.natAbs:ℝ)= |y| *(w.d i:ℝ) := by
    rw [Int.cast_natAbs,Int.cast_abs,← hz,abs_mul,abs_of_pos hd]
  constructor
  · have hk : (1:ℝ) ≤ z.natAbs := by exact_mod_cast (show 1 ≤ z.natAbs from Int.natAbs_pos.mpr hn)
    have hl : (w.d i:ℝ) ≤ 2^size w.t i := by exact_mod_cast w.small _
    rw [abs_inv,← one_div,div_le_iff₀ (abs_pos.mpr hy),mul_comm]
    exact hk.trans (he.trans_le (mul_le_mul_of_nonneg_left hl (abs_nonneg _)))
  · refine ⟨z.natAbs, Int.natAbs_pos.mpr hn,b.numerator hz,?_⟩
    rw [Grid,he,← mul_assoc]
    rcases lt_or_gt_of_ne hy with h|h
    · refine ⟨-(w.d i:ℤ),?_⟩
      rw [abs_of_neg h,mul_neg,inv_mul_cancel₀ hy,neg_one_mul,Int.cast_neg,Int.cast_natCast]
    · refine ⟨(w.d i:ℤ),?_⟩
      rw [abs_of_pos h,inv_mul_cancel₀ hy,one_mul,Int.cast_natCast]

theorem Fits.div (a : Fits w j x) (b : Fits w i y) (h : i<j) : Step w j (x/y) := by
  by_cases hy : y=0
  · rw [hy,div_zero]; exact (Fits.zero ..).now
  obtain ⟨hm,k,hk,hb,hg⟩ := b.inverse hy
  rw [div_eq_mul_inv]
  exact a.scale h hm hk hb hg

theorem Fits.smaller {m n : ℕ} (a : Fits w i (n:ℝ)) (h : m≤n) : Fits w i m :=
  (fits_nat _).mpr (h.trans ((fits_nat _).mp a))

end WM.Bits
