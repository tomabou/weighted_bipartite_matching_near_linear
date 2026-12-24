import WeightedMatching.Growth.Prices
namespace WM.Growth
open Sizing

theorem square_exp (n : ℕ) (h : 4 ≤ n) : n*n ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; nlinarith

theorem exp_cutoff (D a : ℕ) (hd : 0 < D) (L : ℕ)
    (h : (2*a*D+4)^2 ≤ L) : (L+2)^a ≤ 2^(L/D) := by
  let s := L.sqrt
  have hs : 2*a*D+4 ≤ s := Nat.le_sqrt.mpr (by rwa [← pow_two])
  have hh : L+2 ≤ (s+2)*(s+2) := by
    have ht : L < (s+1)*(s+1) := Nat.lt_succ_sqrt _
    nlinarith
  apply (Nat.pow_le_pow_left (hh.trans (square_exp _ (by omega))) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hd).mpr
  calc
    _ ≤ (s+s)*a*D := by gcongr; omega
    _ = s*(2*a*D) := by ring
    _ ≤ s*s := Nat.mul_le_mul_left _ (by omega)
    _ ≤ L := Nat.sqrt_le _

variable {D k : ℕ} {f : ℕ → ℕ}

theorem Bound.eventual (hf : Bound D k f) (hd : 0 < D) :
    ∃ H : ℕ, ∀ L : ℕ, H ≤ L → f L ≤ 2^(L/D*(k+1)) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨(2*(a+5*k)*D+4)^2,fun L h => (ha L).trans ?_⟩
  rw [root,exponent,← pow_mul,add_mul,pow_add,← mul_assoc]
  have hu := Nat.pow_le_pow_left (show 2 ≤ L+2 by omega) (5*k)
  have hv := Nat.mul_le_mul_left ((L+2)^a) hu
  rw [← pow_add] at hv
  apply (Nat.mul_le_mul_right _ (hv.trans (exp_cutoff D _ hd L h))).trans
  rw [← pow_add,mul_add,mul_one,add_comm]

theorem Bound.compare (hf : Bound D k f) (hd : 0 < D) {p q : ℕ} (h : (k+1)*p ≤ D*q) :
    ∃ H : ℕ, ∀ L : ℕ, H ≤ L → f L^p ≤ (2^L)^q := by
  obtain ⟨H,hH⟩ := hf.eventual hd
  refine ⟨H,fun L hl => (Nat.pow_le_pow_left (hH L hl) p).trans ?_⟩
  rw [← pow_mul,← pow_mul,mul_assoc]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ h).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self L D))

end WM.Growth
