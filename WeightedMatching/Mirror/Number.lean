import WeightedMatching.RAM.Read

/-! Number a list of possibly repeated keys in order of first occurrence.
Only addressed cells are initialized. The order depends only on the list. -/
namespace WM.Mirror
open Machine

abbrev Map := Buffer (Option ℕ)
abbrev Index := ℕ × Map

def erase (s : Map) (i : ℕ) := put s i none
def insertKey (a : Index) (i : ℕ) : Index :=
  if (a.2 i).isSome then a else (a.1+1,put a.2 i (some a.1))

def rank (s : Map) (i : ℕ) := (s i).getD 0
def assign (k : List ℕ) (s : Map) : Index := k.foldl insertKey (0,k.foldl erase s)

structure Assigned (K S : Finset ℕ) (a : Index) : Prop where
  size : a.1 = S.card
  marked : ∀ i ∈ S, (a.2 i).isSome
  unseen : ∀ i ∈ K, i ∉ S → a.2 i = none
  small : ∀ i ∈ S, rank a.2 i < a.1
  unique : ∀ i ∈ S, ∀ j ∈ S, rank a.2 i = rank a.2 j → i = j

variable {s : Map} {k : List ℕ} {K S : Finset ℕ} {a : Index} {i : ℕ}

theorem erased (s : Map) (hi : i ∈ k) : k.foldl erase s i = none := by
  induction k using List.reverseRecOn with
  | nil => contradiction
  | append_singleton k j ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,erase]
    by_cases h : i = j
    · simp [h]
    · exact (get_ne h _ _).trans (ih (by simpa [h] using hi))

theorem Assigned.fresh (h : Assigned K S a) (hi : i ∉ S) :
    Assigned K (insert i S) (a.1+1,put a.2 i (some a.1)) := by
  let t := put a.2 i (some a.1)
  have ht (j : ℕ) (hj : j ∈ S) : t j = a.2 j :=
    get_ne (by rintro rfl; contradiction) _ _
  have hn (j : ℕ) (hj : j ∈ S) : rank t j = rank a.2 j := by rw [rank,ht _ hj]; rfl
  have hr : rank t i = a.1 := by simp [rank,t]
  have hl (j : ℕ) (hj : j ∈ S) : rank t j < a.1 := (hn j hj).trans_lt (h.small j hj)
  refine ⟨by rw [Finset.card_insert_of_notMem hi,h.size],?_,?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simp
    · change (t j).isSome
      rw [ht _ hj]; exact h.marked _ hj
  · intro j hj ha
    simp only [Finset.mem_insert,not_or] at ha
    exact (get_ne ha.1 _ _).trans (h.unseen _ hj ha.2)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hr.trans_lt (Nat.lt_succ_self _)
    · exact (hl _ hj).trans (Nat.lt_succ_self _)
  · intro j hj k hk he
    change rank t j = rank t k at he
    rcases Finset.mem_insert.mp hj with hj'|hj' <;> rcases Finset.mem_insert.mp hk with hk'|hk'
    · exact hj'.trans hk'.symm
    · rw [hj'] at he
      exact False.elim ((hl k hk').ne (he.symm.trans hr))
    · rw [hk'] at he
      exact False.elim ((hl j hj').ne (he.trans hr))
    · exact h.unique j hj' k hk' ((hn j hj').symm.trans (he.trans (hn k hk')))

theorem Assigned.next (h : Assigned K S a) (hi : i ∈ K) : Assigned K (insert i S) (insertKey a i) := by
  by_cases he : i ∈ S
  · rwa [insertKey,if_pos (h.marked i he),Finset.insert_eq_of_mem he]
  · simpa only [insertKey,h.unseen i hi he,Option.isSome_none,Bool.false_eq_true,if_false] using h.fresh he

theorem assign_spec (k : List ℕ) (s : Map) :
    Assigned k.toFinset k.toFinset (assign k s) := by
  suffices ∀ l : List ℕ, l ⊆ k →
      Assigned k.toFinset l.toFinset (l.foldl insertKey (0,k.foldl erase s)) from
    this k (List.Subset.refl _)
  intro l hl
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by simp,by simp,fun i hi _ => erased s (List.mem_toFinset.mp hi),by simp,by simp⟩
  | append_singleton l i ih =>
    have h := (ih (fun _ he => hl (List.mem_append_left _ he))).next
      (i := i) (List.mem_toFinset.mpr (hl (by simp)))
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    rwa [show (l++[i]).toFinset = insert i l.toFinset by ext; simp]

end WM.Mirror
