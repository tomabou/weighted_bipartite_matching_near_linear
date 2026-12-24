import Near.Primes
import WeightedMatching.Trie.Mask

/-! Charge every marking, including repeated products, and every conversion
from an index to a field element. A single increasing scan suffices to
materialize all pairs (i, i as a real). -/
namespace WM.Near.Primes
open Machine Machine.Code
noncomputable section

abbrev Label := ℕ × ℝ
def pairOf (i : ℕ) : Label := (i,i)
def tally (z : ℝ × List Label) (i : ℕ) : ℝ × List Label :=
  (z.1+1,(i,z.1)::z.2)
def labels (n : ℕ) := ((List.range n).foldl tally (0,[])).2

theorem counted (n : ℕ) :
    (List.range n).foldl tally (0,[]) = ((n:ℝ),(List.range n).reverse.map pairOf) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,List.foldl_append,ih,tally,pairOf]

theorem labels_eq (n : ℕ) : labels n = (List.range n).reverse.map pairOf := by
  rw [labels,counted]

def keepPrime (d : ℕ) (m : Trie.Mask) (a : Label) :=
  decide (2 ≤ a.1) && !Trie.member d m a.1
def sieve (d n : ℕ) := (labels (n+1)).filter (keepPrime d (Trie.mask d (composites n)))
def primes (L : ℕ) := sieve (width L) (limit L)

theorem keepPrime_iff {d n i : ℕ} (hn : n < 2^d) (hi : i ≤ n) :
    keepPrime d (Trie.mask d (composites n)) (pairOf i) = true ↔ Nat.Prime i := by
  have hf : Trie.Fits d (composites n) := by
    intro a ha
    obtain ⟨_,_,_,_,_,h⟩ := factors.mp ha
    exact h.trans_lt hn
  simp only [keepPrime,pairOf,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true,
    Trie.member_mask hf (hi.trans_lt hn)]
  exact criterion hi

theorem primes_mem (L : ℕ) (a : Label) :
    a ∈ primes L ↔ a.1 ≤ limit L ∧ a.1.Prime ∧ a.2 = (a.1:ℝ) := by
  rw [primes,sieve,labels_eq,List.mem_filter]
  constructor
  · rintro ⟨ha,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have hi' := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_reverse.mp hi))
    exact ⟨hi',(keepPrime_iff (limit_lt L) hi').mp h,rfl⟩
  · rintro ⟨hi,hp,he⟩
    have hh : pairOf a.1 = a := Prod.ext rfl he.symm
    exact ⟨List.mem_map.mpr ⟨a.1,List.mem_reverse.mpr
      (List.mem_range.mpr (Nat.lt_succ_of_le hi)),hh⟩,hh ▸ (keepPrime_iff (limit_lt L) hi).mpr hp⟩

theorem many (L : ℕ) : 2^L ≤ (primes L).length := by
  have h : below (limit L) ⊆ ((primes L).map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨pairOf p,(primes_mem _ _).mpr ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hm),hp,rfl⟩,rfl⟩)
  apply (supply L).trans
  apply (Finset.card_le_card h).trans
  simpa only [List.length_map] using List.toFinset_card_le ((primes L).map Prod.fst)

theorem distinct (L : ℕ) : ((primes L).map Prod.fst).Nodup := by
  rw [primes,sieve,labels_eq]
  apply List.Nodup.sublist (List.filter_sublist.map _)
  rw [List.map_map]
  change ((List.range _).reverse.map id).Nodup
  simp [List.nodup_range]

def bill (d n : ℕ) := 3000*(d+1)^2*(n+1)

namespace P

def labels : Code ℝ Primes.labels :=
  (scan range ((atom .zero).pair (atom .nil))
    ((arg.snd.fst.fst.binary (atom .one) .plus).pair
      ((arg.snd.snd.pair arg.snd.fst.fst).binary arg.snd.fst.snd .cons))).snd

def row : Code ℝ (fun x : ℕ × ℕ => Primes.row x.1 x.2) :=
  (((arg.fst.binary (arg.snd.binary (nat 2) .plusI) .divI).binary (atom .oneI) .minusI).seq
    range).map ((arg.fst.snd.binary (nat 2) .plusI).binary
      (arg.snd.binary (nat 2) .plusI) .mulI)
def composites : Code ℝ Primes.composites := range.flatMap row
def keepPrime : Code ℝ (fun x : (ℕ × Trie.Mask) × Label => Primes.keepPrime x.1.1 x.1.2 x.2) :=
  ((nat 2).binary arg.snd.fst .leI).binary
    (((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.fst)).seq Trie.P.member).unary .negB) .andB

def keep : Code ℝ (fun x : (ℕ × Trie.Mask) × List Label =>
    x.2.filter (Primes.keepPrime x.1.1 x.1.2)) :=
  arg.snd.filter ((arg.fst.fst.pair arg.snd).seq keepPrime)

def sieve : Code ℝ (fun x : ℕ × ℕ => Primes.sieve x.1 x.2) :=
  ((arg.fst.pair ((arg.fst.pair (arg.snd.seq composites)).seq Trie.P.mask)).pair
    ((arg.snd.binary (atom .oneI) .plusI).seq labels)).seq keep

theorem labels_time (n : ℕ) : labels.time n ≤ 110*n+36 := by
  have := range_time (W:=ℝ) n
  rw [labels,snd,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (scan_le _ _ _ _ 65 ?_) _) _)
  · scalar_time; rw [List.length_range]; omega
  · intros; scalar_time; omega

theorem row_time (n i : ℕ) : row.time (n,i) ≤ 100 + 180*(Primes.row n i).length := by
  have := range_time (W:=ℝ) (n/(i+2)-1)
  unfold row
  apply le_trans (map_le _ _ _ 75 ?_)
  · scalar_time; simp only [nat_time,Primes.row,List.length_map,List.length_range]; omega
  · intros; scalar_time; simp only [nat_time]; omega

theorem composites_time (n : ℕ) :
    composites.time n ≤ 200*n+25+218*(Primes.composites n).length := by
  have := range_time (W:=ℝ) n
  unfold composites
  apply le_trans (flatMap_pay _ _ _ 100 180 (fun i _ => row_time n i))
  rw [List.length_range]
  change _ + 218*(Primes.composites n).length ≤ _
  omega

theorem keepPrime_time (d : ℕ) (a : Trie.Mask) (p : Label) :
    keepPrime.time ((d,a),p) ≤ 151*d+100 := by
  have := Trie.P.member_time d a p.1
  unfold keepPrime; scalar_time; simp only [nat_time]; omega

theorem keep_time (d : ℕ) (a : Trie.Mask) (l : List Label) :
    keep.time ((d,a),l) ≤ (151*d+180)*l.length+9 := by
  unfold keep
  apply le_trans (filter_le _ _ _ (151*d+130) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro p _
    have := keepPrime_time d a p
    scalar_time; omega

theorem sieve_time {d n : ℕ} (h : n < 2^d) :
    sieve.time (d,n) ≤ bill d n := by
  have h₁ := labels_time (n+1)
  have h₂ := composites_time n
  have h₃ := Trie.P.mask_time d (Primes.composites n)
  have h₄ := keep_time d (Trie.mask d (Primes.composites n)) (Primes.labels (n+1))
  have he : (Primes.labels (n+1)).length = n+1 := by simp [labels_eq]
  rw [he] at h₄
  have hw := work h
  have hd := Nat.mul_le_mul_left d hw
  unfold sieve bill; scalar_time
  ring_nf at h₁ h₂ h₃ h₄ hw hd ⊢; omega

end P
end
end WM.Near.Primes
