import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! §10.2 — The finite dyadic potential written recursively.
It is a proof device, never evaluated by the strategy. -/
namespace WM.Route.Game
noncomputable section

def score : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1,x => min x (1/2) + score j (2*x)/2

def dust (j : ℕ) := 1/((2:ℝ)*2^j)
def gain (j : ℕ) (x y : ℝ) := 2*score j ((x+y)/2) - score j x - score j y

theorem score_le (j : ℕ) (x : ℝ) : score j x ≤ j*x := by
  induction j generalizing x with
  | zero => simp [score]
  | succ j ih =>
    rw [score]; push_cast
    linarith only [ih (2*x),min_le_left x (1/2)]

theorem score_pos (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ score j x := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    rw [score]
    exact add_nonneg (le_min hx (by norm_num)) (div_nonneg (ih (by positivity)) (by norm_num))

theorem gain_succ (j : ℕ) (x y : ℝ) :
    gain (j+1) x y = (2*min ((x+y)/2) (1/2) - min x (1/2) - min y (1/2)) +
      gain j (2*x) (2*y)/2 := by
  simp only [gain,score]
  rw [show 2*((x+y)/2) = (2*x+2*y)/2 by ring]
  ring

theorem concave (j : ℕ) (x y : ℝ) : 0 ≤ gain j x y := by
  induction j generalizing x y with
  | zero => simp [gain,score]
  | succ j ih =>
    rw [gain_succ]
    apply add_nonneg _ (div_nonneg (ih _ _) (by norm_num))
    rcases min_choice ((x+y)/2) (1/2) with h|h <;> rw [h]
    · linarith only [min_le_left x (1/2),min_le_left y (1/2)]
    · linarith only [min_le_right x (1/2),min_le_right y (1/2)]

theorem gain_lower (j : ℕ) {x y : ℝ} (hx : x ≤ 3/2) (hy : 0 ≤ y) :
    x/3-y-dust j ≤ gain j x y := by
  induction j generalizing x y with
  | zero => simp [dust,gain,score]; linarith
  | succ j ih =>
    rw [gain_succ]
    have ht : dust (j+1) = dust j/2 := by
      rw [dust,dust,pow_succ]; ring
    rw [ht]
    by_cases h : 3/4 ≤ x
    · have hh : 0 < dust j := by unfold dust; positivity
      have hl : 2*min ((x+y)/2) (1/2) ≥ x/3+1/2 := by
        rcases min_choice ((x+y)/2) (1/2) with hh|hh <;> rw [hh] <;> linarith
      linarith only [hl,hh,concave j (2*x) (2*y),min_le_right x (1/2),min_le_left y (1/2)]
    · have hz : 0 ≤ 2*min ((x+y)/2) (1/2) - min x (1/2) - min y (1/2) := by
        simpa [gain,score] using concave 1 x y
      linarith only [ih (x := 2*x) (y := 2*y) (by linarith) (by positivity),hy,hz]

theorem dust_le {s k : ℕ} (hs : s < 2^k) (hk : 2 ≤ k) :
    (s:ℝ)*dust (2*k) ≤ 1/8 := by
  have hn : (4:ℝ) ≤ 2^k := by
    exact le_trans (show (4:ℝ) ≤ 2^2 by norm_num) (pow_le_pow_right₀ (by norm_num) hk)
  have h : (s:ℝ) ≤ 2^k := by exact_mod_cast hs.le
  rw [dust,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),two_mul k,pow_add]
  nlinarith only [h,mul_le_mul_of_nonneg_right hn (show (0:ℝ) ≤ 2^k by positivity)]

end
end WM.Route.Game
