import WeightedMatching.Chain.Design
namespace WM.Growth
open Sizing
open Canopy (height)
noncomputable section

variable {D t k v : ℕ} {f n N : ℕ → ℕ}
theorem Bound.down (hf : Bound D k f) (h : k≤v+t) :
    Bound D v (fun L => f L/root D L^t) := by
  obtain ⟨a,ha⟩ := hf.cast h
  refine ⟨a,fun L => ?_⟩
  have hh := Nat.div_le_div_right (c:=root D L^t) (ha L)
  rw [pow_add,← mul_assoc,Nat.mul_div_cancel _ (pow_pos (root_pos D L) _)] at hh
  exact hh

theorem Bound.swap (hf : Bound D k f) {g : ℕ → ℕ} (h : ∀ L, f L=g L) :
    Bound D k g := hf.mono fun L => (h L).ge

theorem Bound.rootPow (D t : ℕ) : Bound D t (fun L => root D L^t) :=
  ⟨0,by simp⟩
theorem Bound.product (hf : Bound D k f) (j : ℕ) : Bound D k (fun L => f L*j) :=
  hf.mul (Bound.constant D j)
theorem Bound.divRoot (hf : Bound D k f) (J r : ℕ) (h : k≤v+J*r) :
    Bound D v (fun L => f L/Chain.term D J r L) := hf.down h

theorem maxSize (ha : Bound D 1 n) (hj : Bound D t N) :
    Bound D (1+t) (fun L => Robust.maxSize (n L) L (N L)) := by
  have hh := (((((Bound.log D).times 8).times 2).bump 1).times 3).mul ha
  exact ((ha.times 2).add hh).mul hj
theorem resilient (ha : Bound D 1 n) :
    Bound D 1 (fun L => 2*Robust.loss (n L) L) :=
  ((((((Bound.log D).times 8).times 2).bump 1).times 3).mul ha).times 2

variable (hn : Bound D 0 n)
include hn

theorem markAllowance : Bound D 0 (fun L => Canopy.capacity D (n L) L) :=
  ((((((Bound.log D).times 10).plus 2).times 2).plus 1).mul (hn.plus 1)).times (Canopy.height D)

theorem assemble : Bound D 1 (fun L => Canopy.assembleCost D (n L) L) := by
  have hh := ((((hn.plus 1).times 100000).times (Canopy.height D)).plus
    (Canopy.overhead (Canopy.height D)))
  exact (((towerCharge hn).plus 50).add hh).add (((hn.plus D).plus 1).times 1000)

theorem launch (hN : Bound D t N) :
    Bound D (4+t) (fun L => Canopy.launchCost D (n L) L (N L)) := by
  have h₁ := ((towerFee hn).mul hN).plus 50
  have h₂ := ((((hn.plus 1).times 5000).mul hN).times (Canopy.height D)).plus
    (Canopy.overhead (Canopy.height D))
  have h₃ := (((hn.plus 1).times 100000).mul ((hn.times 16).mul hN)).times (Canopy.height D)
  have h₄ := ((((hn.plus D).add hN).plus 1).times 1000)
  exact (((h₁.add h₂).add h₃).add h₄).cast (by omega)

end
end WM.Growth
