import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Common denominators for an arithmetic execution

At time `t` a scalar of rank `r` has magnitude and common denominator at
most `2 ^ size t r`. Denominators divide one another in increasing rank.
One operation can refine the denominators strictly above rank `r` by a
factor of at most `2 ^ (2 * size t r)`. No denominator is an input to
the pseudocode. These are witnesses in the proof.
-/
namespace WM.Bits

def size (t r : ℕ) : ℕ := (2*(t+1))^(r+1)

def cap := 8

namespace size
variable {t u i j : ℕ}
theorem mono (h : t≤u) (k : i≤j) : size t i ≤ size u j :=
  (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.succ_le_succ h)) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ k))

theorem step (t r : ℕ) : size t r + 1 ≤ size (t+1) r :=
  Nat.pow_lt_pow_left (by omega : 2*(t+1)<2*(t+1+1)) (Nat.succ_ne_zero _)

theorem gap (t : ℕ) (h : i<j) : size t j + 2*size t i ≤ size (t+1) j := by
  cases j with
  | zero => omega
  | succ j =>
    have hi := mono (t:=t) le_rfl (Nat.le_of_lt_succ h)
    have hi' := mono (i:=j) (Nat.le_succ t) le_rfl
    calc
      _ ≤ size t (j+1) + 2*size t j := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hi) _
      _ = size t j * (2*(t+1+1)) := by unfold size; rw [pow_succ _ (j+1)]; ring
      _ ≤ size (t+1) j * (2*(t+1+1)) := Nat.mul_le_mul_right _ hi'
      _ = size (t+1) (j+1) := (pow_succ _ _).symm
end size

structure Window where
  t : ℕ
  d : ℕ → ℕ
  pos : ∀ r, 0 < d r
  nested : ∀ {i j}, i≤j → d i ∣ d j
  small : ∀ r, d r ≤ 2 ^ size t r

variable {w v u : Window} {i j k : ℕ} {x y : ℝ}

structure Later (w v : Window) : Prop where
  time : w.t ≤ v.t
  dvd : ∀ r, w.d r ∣ v.d r

theorem Later.refl (w : Window) : Later w w := ⟨le_rfl,fun _ => dvd_refl _⟩
theorem Later.trans (a : Later w v) (b : Later v u) : Later w u :=
  ⟨a.time.trans b.time,fun i => dvd_trans (a.dvd i) (b.dvd i)⟩

def Window.tick (w : Window) : Window where
  t := w.t + 1
  d := w.d
  pos := w.pos
  nested := w.nested
  small i := (w.small i).trans (Nat.pow_le_pow_right (by decide)
    (size.mono (Nat.le_succ _) le_rfl))
theorem Window.later (w : Window) : Later w w.tick :=
  ⟨Nat.le_succ _, fun _ => dvd_refl _⟩

def Window.refine (w : Window) (i k : ℕ) (hp : 0 < k) (hb : k ≤ 2^(2*size w.t i)) :
    Window where
  t := w.t+1
  d j := if i < j then w.d j * k else w.d j
  pos j := by split; exact Nat.mul_pos (w.pos _) hp; exact w.pos _
  nested := by
    intro a b hab
    split
    · next hi =>
      rw [if_pos (hi.trans_le hab)]
      exact Nat.mul_dvd_mul (w.nested hab) (dvd_refl _)
    · split
      · exact dvd_mul_of_dvd_left (w.nested hab) _
      · exact w.nested hab
  small j := by
    split
    · next h =>
      refine (Nat.mul_le_mul (w.small j) hb).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (size.gap _ h)
    · exact w.tick.small j

theorem Window.refinement (hp : 0 < k) (hb : k ≤ 2^(2*size w.t i)) :
    Later w (w.refine i k hp hb) := by
  refine ⟨Nat.le_succ _,fun r => ?_⟩
  change w.d r ∣ if i<r then _ else _
  split
  · exact dvd_mul_right _ _
  · exact dvd_refl _

def Grid (d : ℕ) (x : ℝ) := ∃ z : ℤ, x * (d:ℝ) = z

theorem Grid.change {d e : ℕ} (h : Grid d x) (he : d ∣ e) : Grid e x := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨u,rfl⟩ := he
  exact ⟨z*u,by rw [Nat.cast_mul,← mul_assoc,hz,Int.cast_mul,Int.cast_natCast]⟩

structure Fits (w : Window) (r : ℕ) (x : ℝ) : Prop where
  mag : |x| ≤ 2 ^ size w.t r
  grid : Grid (w.d r) x

theorem Fits.lift (h : Fits w i x) (h₁ : Later w v) (h₂ : i ≤ j) : Fits v j x :=
  ⟨h.mag.trans (pow_le_pow_right₀ (by norm_num) (size.mono h₁.time h₂)),
   h.grid.change (dvd_trans (h₁.dvd i) (v.nested h₂))⟩
theorem Fits.up (h : Fits w i x) (h₂ : i ≤ j) : Fits w j x := h.lift (.refl _) h₂
theorem Fits.keep (h : Fits w i x) (h₁ : Later w v) : Fits v i x := h.lift h₁ le_rfl

theorem Fits.zero (w : Window) (i : ℕ) : Fits w i 0 :=
  ⟨by rw [abs_zero]; positivity,0,by simp⟩
theorem Fits.one (w : Window) (i : ℕ) : Fits w i 1 :=
  ⟨by rw [abs_one]; exact one_le_pow₀ (by norm_num), w.d i,by simp⟩
theorem fits_nat (n : ℕ) : Fits w i n ↔ n ≤ 2 ^ size w.t i := by
  constructor
  · intro h
    have hm := h.mag
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at hm
    exact_mod_cast hm
  · intro h
    exact ⟨by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h,
      (n:ℤ)*w.d i,by simp⟩

theorem Fits.numerator (h : Fits w i x) {z : ℤ} (hz : x*(w.d i:ℝ) = z) :
    z.natAbs ≤ 2^(2*size w.t i) := by
  have hd : (w.d i:ℝ) ≤ 2^size w.t i := by exact_mod_cast w.small i
  have hu : (z.natAbs:ℝ) ≤ 2^(2*size w.t i) := by
    rw [Int.cast_natAbs,Int.cast_abs,← hz,abs_mul,abs_of_nonneg (a:=(w.d i:ℝ)) (Nat.cast_nonneg _),
      two_mul,pow_add]
    exact mul_le_mul h.mag hd (Nat.cast_nonneg _) (by positivity)
  exact_mod_cast hu

/-- An ordinary signed numerator and positive denominator, each bounded
by a power of two. This also bounds a reduced representation. -/
def Encoded (b : ℕ) (x : ℝ) :=
  ∃ (a : ℤ) (d : ℕ), 0<d ∧ a.natAbs≤2^b ∧ d≤2^b ∧ x*(d:ℝ)=a

theorem Fits.encoded {b : ℕ} (h : Fits w i x) (hb : 2*size w.t i≤b) : Encoded b x := by
  obtain ⟨z,hz⟩ := h.grid
  exact ⟨z,w.d i,w.pos _,(h.numerator hz).trans (Nat.pow_le_pow_right (by decide) hb),
    (w.small _).trans (Nat.pow_le_pow_right (by decide) (by omega)),hz⟩

end WM.Bits
