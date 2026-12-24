import WeightedMatching.Problem
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic rules for composing charged subprograms. We postpone real
powers to the final statement. Constants depend on p but never on the input. -/
namespace WM.Near

def Cost (p C m T : ℕ) := T^p ≤ C*(m+1)^(p+1)

namespace Cost
variable {p A B m n x y : ℕ}

theorem mono (h : Cost p A m x) (hy : y ≤ x) : Cost p A m y :=
  (Nat.pow_le_pow_left hy p).trans h

theorem enlarge (h : Cost p A m x) (hy : A ≤ B) : Cost p B m x :=
  le_trans h (Nat.mul_le_mul_right _ hy)

theorem increase (h : Cost p A m x) (hm : m ≤ n) : Cost p A n x :=
  le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) _))

theorem resize (h : Cost p A m x) {a : ℕ} (hm : m+1 ≤ a*(n+1)) :
    Cost p (A*a^(p+1)) n x := by
  apply le_trans h
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)

theorem add (ha : Cost p A m x) (hb : Cost p B m y) :
    Cost p (2^p*(A+B)) m (x+y) := by
  apply (Nat.pow_le_pow_left (show x+y ≤ 2*max x y by omega) p).trans
  rw [mul_pow,mul_assoc]
  apply Nat.mul_le_mul_left
  rcases le_total x y with h|h
  · rw [max_eq_right h]; exact hb.enlarge (Nat.le_add_left _ _)
  · rw [max_eq_left h]; exact ha.enlarge (Nat.le_add_right _ _)

theorem linear (p : ℕ) {a : ℕ} (h : x ≤ a*(m+1)) : Cost p (a^p) m x := by
  apply (Nat.pow_le_pow_left h p).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))

theorem quad (hp : 0 < p) (h : Cost p A m x) : x ≤ A*(m+1)^2 := by
  have h₁ : p+1 ≤ 2*p := by omega
  have h₂ : x^p ≤ (A*(m+1)^2)^p := by
    rw [mul_pow,← pow_mul]
    exact le_trans h (Nat.mul_le_mul (Nat.le_self_pow hp.ne' A)
      (Nat.pow_le_pow_right (Nat.succ_pos _) h₁))
  by_contra! hn
  exact (Nat.pow_lt_pow_left hn hp.ne').not_ge h₂

end Cost
end WM.Near
