import WeightedMatching.ScanInv
import WeightedMatching.Trie.Table
import Mathlib.Data.List.Perm.Basic

/-! Stable grouping by one integer key. The proof of pop also covers
a group that has been constructed in a different order. -/
namespace WM.Trie
open Machine Machine.Code

abbrev Bags (A : Type) := T (List A)
variable {A : Type} {n i : ℕ} {a : A} {l r : List A} {key : A → ℕ} {t : Bags A}

def bucket (n : ℕ) (t : Bags A) (i : ℕ) := lookup n t i []
def pop (n : ℕ) (t : Bags A) (i : ℕ) := put n t (i,(bucket n t i).tail)
def add (n : ℕ) (t : Bags A) (i : ℕ) (a : A) := put n t (i,a::bucket n t i)
def group (n : ℕ) (key : A → ℕ) (l : List A) :=
  l.foldr (fun a t => add n t (key a) a) .empty

def segment (key : A → ℕ) (l : List A) (i : ℕ) := l.filter (fun a => decide (key a = i))
def Bounded (n : ℕ) (key : A → ℕ) (l : List A) := ∀ a ∈ l, key a < 2^n

structure Stores (n : ℕ) (key : A → ℕ) (t : Bags A) (l : List A) : Prop where
  fit : Bounded n key l
  eq : ∀ i, i < 2^n → (bucket n t i).Perm (segment key l i)

theorem bucket_put (t : Bags A) (s : List A) {j : ℕ} (hi : i < 2^n) (hj : j < 2^n) :
    bucket n (put n t (i,s)) j = if i = j then s else bucket n t j := by
  rw [bucket,lookup,put,get_set _ _ _ hi hj]
  by_cases he : i = j <;> simp [he,Ne.symm,bucket,lookup]

theorem bucket_group (h : Bounded n key l) (hi : i < 2^n) :
    bucket n (group n key l) i = segment key l i := by
  induction l with
  | nil => simp [group,bucket,lookup,segment]
  | cons b l ih =>
    change bucket n (add n (group n key l) (key b) b) i = _
    rw [add,bucket_put _ _ (h _ List.mem_cons_self) hi]
    have he := ih (fun _ hb => h _ (List.mem_cons_of_mem _ hb))
    by_cases hb : key b = i
    · rw [if_pos hb,hb,he]
      simp [segment,hb]
    · rw [if_neg hb,he]
      simp [segment,hb]

theorem stores_group (h : Bounded n key l) : Stores n key (group n key l) l :=
  ⟨h,fun _ hi => (bucket_group h hi) ▸ List.Perm.refl _⟩

theorem Stores.empty (h : Stores n key t l) (he : bucket n t i = []) (a : A) (ha : a ∈ l) :
    key a ≠ i := by
  intro hx
  subst i
  have hh := (h.eq _ (h.fit a ha)).mem_iff.mpr (show a ∈ segment key l (key a) by simp [segment,ha])
  rw [he] at hh; contradiction

theorem Stores.take (h : Stores n key t l) (hi : i < 2^n) (he : bucket n t i = a::r) :
    key a = i ∧ ∃ q : List A, l.Perm (a::q) ∧ Stores n key (pop n t i) q := by
  have hm : a ∈ segment key l i := (h.eq _ hi).mem_iff.mp (by simp [he])
  obtain ⟨ha,hk⟩ := List.mem_filter.mp hm
  have hx := of_decide_eq_true hk
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  have hp : (u++a::v).Perm (a::(u++v)) := List.perm_middle
  refine ⟨hx,u++v,hp,fun b hb => h.fit _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hb)),?_⟩
  intro j hj
  have hh := (h.eq j hj).trans (hp.filter (fun a => decide (key a = j)))
  rw [pop,bucket_put _ _ hi hj]
  by_cases he' : i = j
  · subst j
    simp only [he,List.filter_cons,hk,if_true] at hh
    rw [if_pos rfl,he,List.tail_cons]
    exact hh.cons_inv
  · rw [if_neg he']
    simpa only [List.filter_cons,hx,decide_eq_true_eq,if_neg he'] using hh

namespace P

def bucket : Code ℝ (fun x : ℕ × Bags A × ℕ => Trie.bucket x.1 x.2.1 x.2.2) :=
  get.binary (atom .nil) .getD

def pop : Code ℝ (fun x : ℕ × Bags A × ℕ => Trie.pop x.1 x.2.1 x.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair
    (arg.snd.snd.pair ((bucket.unary .tail).unary .some)))).seq write

def add : Code ℝ (fun x : (ℕ × Bags A × ℕ) × A => Trie.add x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  (arg.fst.fst.pair (arg.fst.snd.fst.pair
    (arg.fst.snd.snd.pair ((arg.snd.binary (arg.fst.seq bucket) .cons).unary .some)))).seq write

def group (k : Code ℝ key) : Code ℝ (fun x : ℕ × List A => Trie.group x.1 key x.2) :=
  backward arg.snd (atom .empty)
    (((arg.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.seq k))).pair arg.snd.snd).seq add)

theorem bucket_time (n : ℕ) (t : Bags A) (i : ℕ) : bucket.time (n,t,i) ≤ 151*n+46 := by
  have := get_time (W := ℝ) n i t
  unfold bucket; scalar_time; omega

theorem pop_time (n : ℕ) (t : Bags A) (i : ℕ) : pop.time (n,t,i) ≤ 382*n+145 := by
  have := bucket_time n t i
  have := write_time (W := ℝ) n i t (some (Trie.bucket n t i).tail)
  unfold pop; scalar_time; omega

theorem add_time (n : ℕ) (t : Bags A) (i : ℕ) (a : A) : add.time ((n,t,i),a) ≤ 382*n+155 := by
  have := bucket_time n t i
  have := write_time (W := ℝ) n i t (some (a::Trie.bucket n t i))
  unfold add; scalar_time; omega

theorem group_time (k : Code ℝ key) {c : ℕ} (h : ∀ a, k.time a ≤ c) (n : ℕ) (l : List A) :
    (group k).time (n,l) ≤ (382*n+210+c)*l.length+9 := by
  unfold group
  apply le_trans (backward_le _ _ _ _ (382*n+185+c) ?_)
  · scalar_time; rw [show 25+(382*n+185+c) = 382*n+210+c by omega]; omega
  · intro a _ t
    have := h a
    have := add_time n t (key a) a
    scalar_time; omega

end P
end WM.Trie
