import WeightedMatching.Sizing.Robust

/-!
# Size accounting

For fixed D, degree k means bounded by the kth power of the auxiliary
root, times a polynomial in L. This is a pure inequality on natural
numbers. In particular the exponent k is tracked separately from the
degree of that polynomial, which may depend on D.
-/
namespace WM.Growth
open Sizing
def Bound (D k : ℕ) (f : ℕ → ℕ) :=
  ∃ a : ℕ, ∀ L : ℕ, f L ≤ (L+2)^a * root D L^k

variable {D k m : ℕ} {f g : ℕ → ℕ}
namespace Bound

theorem constant (D i : ℕ) : Bound D 0 (fun _ => i) := by
  refine ⟨i,fun L => ?_⟩
  rw [pow_zero,mul_one]
  exact (Nat.lt_two_pow_self (n := i)).le.trans (Nat.pow_le_pow_left (by omega) _)

theorem log (D : ℕ) : Bound D 0 (fun L => L) :=
  ⟨1,fun L => by rw [pow_zero,mul_one,pow_one]; exact Nat.le_add_right _ _⟩

theorem unit (D : ℕ) : Bound D 1 (root D) :=
  ⟨0,fun L => by rw [pow_zero,pow_one,one_mul]⟩

theorem mono (hf : Bound D k f) (h : ∀ L, g L ≤ f L) : Bound D k g := by
  obtain ⟨a,ha⟩ := hf; exact ⟨a,fun L => (h L).trans (ha L)⟩

theorem cast (hf : Bound D k f) (h : k ≤ m) : Bound D m f := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,fun L => (ha L).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (root_pos D L) h))⟩

theorem mul (hf : Bound D k f) (hg : Bound D m g) :
    Bound D (k+m) (fun L => f L*g L) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun L => (Nat.mul_le_mul (ha L) (hb L)).trans ?_⟩
  rw [pow_add,pow_add]; exact le_of_eq (by ring)

theorem add (hf : Bound D k f) (hg : Bound D m g) :
    Bound D (max k m) (fun L => f L+g L) := by
  obtain ⟨a,ha⟩ := hf.cast (le_max_left k m)
  obtain ⟨b,hb⟩ := hg.cast (le_max_right k m)
  refine ⟨a+b+1,fun L => (Nat.add_le_add (ha L) (hb L)).trans ?_⟩
  rw [← add_mul,pow_succ']
  apply Nat.mul_le_mul_right
  have h1 := Nat.pow_le_pow_right (show 0 < L+2 by omega) (Nat.le_add_right a b)
  have h2 := Nat.pow_le_pow_right (show 0 < L+2 by omega) (Nat.le_add_left b a)
  rw [add_mul,two_mul]; omega

theorem pow (hf : Bound D k f) (m : ℕ) : Bound D (k*m) (fun L => f L^m) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*m,fun L => (Nat.pow_le_pow_left (ha L) m).trans ?_⟩
  rw [mul_pow,pow_mul,pow_mul]

theorem div (hf : Bound D k f) (g : ℕ → ℕ) : Bound D k (fun L => f L / g L) :=
  hf.mono fun _ => Nat.div_le_self _ _

theorem lower (hf : Bound D (k+1) f) : Bound D k (fun L => f L / root D L) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a,fun L => ?_⟩
  have hh := Nat.div_le_div_right (c := root D L) (ha L)
  rw [pow_succ,← mul_assoc,Nat.mul_div_cancel _ (root_pos D L)] at hh
  exact hh

theorem plus (hf : Bound D k f) (j : ℕ) : Bound D k (fun L => f L+j) := by
  simpa only [max_eq_left (Nat.zero_le k)] using hf.add (constant D j)
theorem times (hf : Bound D k f) (j : ℕ) : Bound D k (fun L => j*f L) := by
  simpa only [zero_add] using (constant D j).mul hf
theorem bump (hf : Bound D k f) (j : ℕ) : Bound D k (fun L => j+f L) := by
  simpa only [max_eq_right (Nat.zero_le k)] using (constant D j).add hf

end Bound
end WM.Growth
