import Near.Primes
import Near.Leaf
import Mathlib.Data.Nat.Factorization.Basic

/-!
Binary secondary costs. The code enumerates all small moduli and residue
classes, with no primality testing. The analysis only needs primes to
certify that some trial distinguishes one out of a small set of keys.
-/
namespace WM.BinaryNear
open Near Finset
noncomputable section

def depth (L : ℕ) := L+2
def need (L : ℕ) := (2*depth L)*(2*L)+1
def half (t : ℕ) := 4*(t+1)^2
def bound (L : ℕ) := 2*half (need L)
abbrev Trial := ℕ × ℕ
def tests (b : ℕ) := (List.range b).flatMap fun i =>
  (List.range b).map fun a => (i+1,a)
def bucket (t : Trial) (u : ℕ) := decide (u % t.1 = t.2)

theorem tests_length (b : ℕ) : (tests b).length = b*b := by
  unfold tests
  generalize h : List.range b = l
  have he : l.length=b := h ▸ List.length_range
  suffices ∀ u : List ℕ,
      (u.flatMap fun i => l.map fun a => (i+1,a)).length = u.length*b from
    (this l).trans (by rw [he])
  intro u
  induction u with
  | nil => simp
  | cons i u ih => simp [ih,he,Nat.succ_mul,add_comm]

theorem primes (t : ℕ) : t ≤ (Primes.below (2*half t)).card := by
  have ha : 4 ≤ half t := Nat.le_mul_of_pos_right _ (by positivity)
  have hh : 2*half t ≤ 2^(2*t+3) := by
    calc
      _ ≤ 2*(4*(2^t)^2) := by
        have : t+1 ≤ 2^t := Nat.lt_two_pow_self
        unfold half; gcongr
      _ = _ := by rw [pow_add,two_mul t,pow_add]; ring
  have hx := ((Primes.binom_lower _ ha).trans (Primes.binom_upper _ (by omega))).trans
    (Nat.pow_le_pow_left hh _)
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hx
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t+3 by omega)
  apply le_trans _ hx
  unfold half
  nlinarith

theorem few {n m : ℕ} (hp : 0 < n) (hn : n < 2^m) : n.primeFactors.card ≤ m := by
  have he : 2^n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _x ∈ n.primeFactors, (2:ℕ) := (prod_const _).symm
      _ ≤ ∏ x ∈ n.primeFactors, x :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun x hx => (Nat.prime_of_mem_primeFactors hx).two_le)
      _ ≤ _ := Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (he.trans hn.le)

def diff (u v : ℕ) := max u v - min u v

theorem collides {x y d : ℕ} (hd : d.Prime) (h : x ≠ y) (he : x%d = y%d) :
    d ∈ (diff x y).primeFactors := by
  apply (Nat.mem_primeFactors).mpr
  have := (Nat.modEq_iff_dvd' (n:=d) (min_le_max (a:=x) (b:=y)))
  refine ⟨hd,this.mp ?_,by unfold diff; omega⟩
  rcases le_total x y with hx|hx
  · rw [min_eq_left hx,max_eq_right hx]; exact he
  · rw [min_eq_right hx,max_eq_left hx]; exact he.symm

theorem single {L : ℕ} {S : Finset EdgeR} {f : EdgeR → ℕ} {e : EdgeR}
    (hx : ∀ a ∈ S, f a < 2^(2*L)) (hf : Set.InjOn f S)
    (hs : S.card ≤ 2*depth L) (he : e ∈ S) :
    ∃ t ∈ tests (bound L), bucket t (f e) = true ∧
      ∀ a ∈ S, a ≠ e → bucket t (f a) = false := by
  let bad := fun a => (diff (f e) (f a)).primeFactors
  let Z := (S.erase e).biUnion bad
  have hb : Z.card < need L := by
    have hbad : ∀ a ∈ S.erase e, (bad a).card ≤ 2*L := by
      intro a ha
      obtain ⟨hne,hmem⟩ := mem_erase.mp ha
      have hne' : f e ≠ f a := fun h => hne (hf hmem he h.symm)
      apply few (by unfold diff; omega)
      have := hx a hmem; have := hx e he
      unfold diff; omega
    exact lt_of_le_of_lt (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hbad))
      (by rw [smul_eq_mul]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans hs)))
  have hns : ¬ Primes.below (bound L) ⊆ Z :=
    fun h => hb.not_ge ((primes (need L)).trans (card_le_card h))
  obtain ⟨d,hd,hz⟩ := not_subset.mp hns
  obtain ⟨hd,hp⟩ := mem_filter.mp hd
  have hd' : d ≤ bound L := Nat.le_of_lt_succ (mem_range.mp hd)
  refine ⟨(d,f e%d),?_,decide_eq_true rfl,?_⟩
  · have hd := hp.pos
    exact List.mem_flatMap.mpr ⟨d-1,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨_,List.mem_range.mpr ((Nat.mod_lt (f e) hd).trans_le hd'),
        by rw [Nat.sub_add_cancel hd]⟩⟩
  · intro a ha hne
    apply decide_eq_false
    intro h
    exact hz (mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨hne,ha⟩,
      collides hp (fun h => hne (hf ha he h.symm)) h.symm⟩)

end
end WM.BinaryNear
