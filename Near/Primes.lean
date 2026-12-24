import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A deterministic supply of short scalar tie-breakers. Only single small
indices and their reciprocals are generated. The product in the proof
of separation is never computed by the machine.
-/
namespace WM.Near.Primes
open Finset
noncomputable section

def half (L : ℕ) := 4*(L+1)*2^L
def limit (L : ℕ) := 2*half L
def width (L : ℕ) := 2*L+4
def below (n : ℕ) := (Finset.range (n+1)).filter Nat.Prime

theorem limit_lt (L : ℕ) : limit L < 2^width L := by
  have h : L+1 ≤ 2^L := Nat.lt_two_pow_self
  calc
    _ ≤ 2*(4*2^L*2^L) := by unfold limit half; gcongr
    _ = 2^(2*L+3) := by rw [pow_add,two_mul L,pow_add]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem binom_lower (n : ℕ) (hn : 4 ≤ n) : 2^n ≤ n.centralBinom := by
  have hf := Nat.four_pow_lt_mul_centralBinom n hn
  rw [show (4:ℕ) = 2*2 from rfl, mul_pow] at hf
  exact (Nat.le_of_mul_le_mul_left
    (hf.le.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)) (by positivity : 0 < 2^n))

theorem binom_upper (n : ℕ) (hn : 0 < n) :
    n.centralBinom ≤ (2*n)^(below (2*n)).card := by
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have he : (∏ p ∈ below (2*n), f p) = n.centralBinom := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) ?_).trans
      (Nat.prod_pow_factorization_centralBinom n)
    intro p hp hx
    have h : ¬p.Prime := fun h => hx (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp only [f,Nat.factorization_eq_zero_of_non_prime _ h,pow_zero]
  calc
    _ = ∏ p ∈ below (2*n), f p := he.symm
    _ ≤ ∏ _p ∈ below (2*n), 2*n := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p _
      exact Nat.pow_factorization_choose_le (by omega)
    _ = _ := Finset.prod_const _

theorem supply (L : ℕ) : 2^L ≤ (below (limit L)).card := by
  have hh : 4 ≤ half L := by
    unfold half
    exact (show 4 ≤ 4*(L+1) by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h : 2^half L ≤ (2^width L)^(below (limit L)).card :=
    ((binom_lower _ hh).trans (binom_upper _ (by omega))).trans
      (Nat.pow_le_pow_left (limit_lt L).le _)
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  have hw : width L ≤ 4*(L+1) := by unfold width; omega
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right (2^L) hw).trans h)
    (by unfold width; omega)

/-- All products of two integers at least two and at most n in product.
Enumeration includes repeats. -/
def row (n i : ℕ) :=
  (List.range (n/(i+2)-1)).map (fun j => (i+2)*(j+2))
def composites (n : ℕ) := (List.range n).flatMap (row n)

theorem factors {n v : ℕ} :
    v ∈ composites n ↔ ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ a*b = v ∧ v ≤ n := by
  simp only [composites,List.mem_flatMap,row,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,_,j,hj,rfl⟩
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < i+2)).mp
      (show j+2 ≤ n/(i+2) by omega)
    exact ⟨i+2,j+2,by omega,by omega,rfl,by rwa [mul_comm]⟩
  · rintro ⟨a,b,ha,hb,rfl,h⟩
    have hat := (Nat.le_mul_of_pos_right a (show 0 < b by omega)).trans h
    have hd : b ≤ n/a := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
    refine ⟨a-2,by omega,b-2,?_,?_⟩
    · rw [Nat.sub_add_cancel ha]; omega
    · rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb]

theorem criterion {n v : ℕ} (hv : v ≤ n) :
    (2 ≤ v ∧ v ∉ composites n) ↔ v.Prime := by
  constructor
  · rintro ⟨hv',h⟩
    by_contra hn
    obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq hv').mp hn
    have ha' : 2 ≤ a := by
      by_contra! h'
      rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> simp at he <;> omega
    have hb' : 2 ≤ b := by
      by_contra! h'
      rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> simp at he <;> omega
    exact h (factors.mpr ⟨a,b,ha',hb',he,hv⟩)
  · intro hp
    refine ⟨hp.two_le, fun h => ?_⟩
    obtain ⟨a,b,ha,hb,rfl,_⟩ := factors.mp h
    exact (Nat.not_prime_iff_exists_mul_eq hp.two_le).mpr
      ⟨a,b,by nlinarith,by nlinarith,rfl⟩ hp

theorem dyadic (n d : ℕ) :
    ∑ i ∈ Finset.range (2^d), (n/(i+2)-1) ≤ (d+1)*n := by
  induction d with
  | zero => simp; omega
  | succ d ih =>
    rw [pow_succ,mul_two,Finset.sum_range_add,Nat.succ_mul]
    apply Nat.add_le_add ih
    calc
      _ ≤ ∑ _i ∈ Finset.range (2^d), n/2^d := by
        apply Finset.sum_le_sum
        intro i _
        exact (Nat.sub_le _ _).trans (Nat.div_le_div_left (by omega) (by positivity))
      _ ≤ n := by
        rw [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm]
        exact Nat.div_mul_le_self _ _

theorem work {n d : ℕ} (h : n < 2^d) : (composites n).length ≤ (d+1)*n := by
  rw [composites,List.length_flatMap,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [row,List.length_map,List.length_range]
  exact (Finset.sum_le_sum_of_subset (Finset.range_mono h.le)).trans (dyadic n d)

end
end WM.Near.Primes
