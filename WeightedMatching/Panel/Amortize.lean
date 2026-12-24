import WeightedMatching.Panel.Theorem
import Mathlib.Data.Nat.Log

/-! The discrete integral of log₂ has a bounded marginal cost and
loses at least the smaller mass at each split. -/
namespace WM.Route.Panel
open Cut Repair Finset

def reserveCost : ℕ → ℕ
  | 0 => 0
  | u+1 => reserveCost u + Nat.log 2 (u+1)

theorem reserve_grow (u v k : ℕ) (h : u+v < 2^k) :
    reserveCost (u+v) ≤ reserveCost u + k*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [← add_assoc] at h ⊢
    have ht := Nat.log_lt_of_lt_pow (show u+v+1 ≠ 0 by omega) h
    rw [reserveCost,Nat.mul_succ]
    have := ih (by omega)
    omega

theorem reserve_split (u v : ℕ) (h : v ≤ u) :
    reserveCost u+reserveCost v+v ≤ reserveCost (u+v) := by
  induction v with
  | zero => simp [reserveCost]
  | succ v ih =>
    have ht := Nat.log_mono_right (b := 2) (show (v+1)*2 ≤ u+v+1 by omega)
    rw [Nat.log_mul_base (by decide) (by omega)] at ht
    rw [← add_assoc (a := u),reserveCost,reserveCost]
    have := ih (by omega)
    omega

theorem reserve_bound (k u : ℕ) (h : u < 2^k) : reserveCost u ≤ k*u := by
  simpa [reserveCost] using reserve_grow 0 u k (by simpa)

variable {p : Rule} {g d z : ℕ} {x y : Part} {V : Verts} {E : Edges} {m : Mass}

theorem Valid.size (h : Valid p d V E m x) : Repair.size x.1 = volume m V := h.1.table.size

end WM.Route.Panel
