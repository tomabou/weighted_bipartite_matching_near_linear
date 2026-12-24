import WeightedMatching.Journal.Time
import WeightedMatching.Trie.Winner

/-! Sparse integer measures. The stored total pays for enumeration
by removing one unit at a time from a persistent snapshot. -/
namespace WM.Route.Tally
open Trie Cut Repair Finset

abbrev Bag := ℕ × T (ℕ × ℕ)
def zero : Bag := (0,.empty)
def val (n : ℕ) (a : Bag) : Mass := fun i => (lookup n a.2 i (0,0)).2
def entry (i d : ℕ) : Option (ℕ × ℕ) := if decide (d = 0) then none else some (i,d)
def change (n : ℕ) (a : Bag) (i d : ℕ) : Bag :=
  (a.1-val n a i+d,set first n a.2 i (entry i d))
def bump (n : ℕ) (a : Bag) (i d : ℕ) := change n a i (val n a i+d)
def Fit (n : ℕ) (V : Verts) := ∀ v ∈ V, v < 2^n
def scope (n : ℕ) := range (2^n)

structure Valid (n : ℕ) (a : Bag) : Prop where
  built : Built first n a.2
  data : ∀ i < 2^n, get n a.2 i = entry i (val n a i)
  total : a.1 = volume (val n a) (scope n)

structure Rep (n : ℕ) (a : Bag) (V : Verts) (m : Mass) : Prop extends Valid n a where
  fit : Fit n V
  eq : ∀ i < 2^n, val n a i = trim V m i

variable {n i j d : ℕ} {V U : Verts} {a : Bag} {m : Mass}

theorem valid_zero (n : ℕ) : Valid n zero :=
  ⟨built_empty rfl _,by simp [zero,val,lookup,entry],by simp [zero,val,lookup,volume]⟩

@[simp] theorem val_zero (n i : ℕ) : val n zero i = 0 := by simp [val,zero,lookup]

theorem entry_val (i d : ℕ) : ((entry i d).getD (0,0)).2 = d := by
  by_cases h : d = 0 <;> simp [entry,h]

@[simp] theorem val_change (n : ℕ) (a : Bag) (i d : ℕ) : val n (change n a i d) i = d := by
  simp only [val,lookup,change,get_set_self,entry_val]
theorem val_ne (hi : i < 2^n) (hj : j < 2^n) (hne : j ≠ i) (a : Bag) (d : ℕ) :
    val n (change n a i d) j = val n a j := by
  simp only [val,lookup,change,get_set_ne _ _ _ hi hj hne]
theorem val_bump (hi : i < 2^n) (hj : j < 2^n) (a : Bag) (d : ℕ) :
    val n (bump n a i d) j = val n a j + if j = i then d else 0 := by
  by_cases hh : j = i
  · simp [bump,hh]
  · rw [bump,val_ne hi hj hh,if_neg hh,add_zero]

theorem Valid.le (h : Valid n a) (hi : i < 2^n) : val n a i ≤ a.1 := by
  rw [h.total]; exact single_le_sum (f := val n a) (by intros; omega) (mem_range.mpr hi)

theorem Valid.set (h : Valid n a) (hi : i < 2^n) (d : ℕ) : Valid n (change n a i d) := by
  refine ⟨h.built.set _ _,?_,?_⟩
  · intro j hj
    by_cases h' : j = i
    · subst j; rw [val_change]; exact get_set_self _ _ _ _ _
    · rw [val_ne hi hj h']
      exact (get_set_ne _ _ _ hi hj h').trans (h.data _ hj)
  · have hm : i ∈ scope n := mem_range.mpr hi
    have ht : (∑ j ∈ (scope n).erase i, val n (change n a i d) j) =
        ∑ j ∈ (scope n).erase i, val n a j := by
      apply sum_congr rfl
      intro j hj
      exact val_ne hi (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1 _ _
    have hs := h.total
    rw [volume,← sum_erase_add _ _ hm] at hs
    rw [volume,← sum_erase_add _ _ hm,ht,val_change]
    change a.1-val n a i+d = _
    omega

theorem Valid.bump (h : Valid n a) (hi : i < 2^n) (d : ℕ) :
    Valid n (Tally.bump n a i d) ∧ (Tally.bump n a i d).1 = a.1+d :=
  ⟨h.set hi _,by have := h.le hi; unfold Tally.bump change; dsimp only; omega⟩

theorem Rep.size (h : Rep n a V m) : a.1 = volume m V := by
  have hs : V ⊆ scope n := fun _ hi => mem_range.mpr (h.fit _ hi)
  rw [h.total,volume_ext (S := scope n) (fun i hi => h.eq i (mem_range.mp hi)),volume_trim,
    inter_eq_right.mpr hs]
theorem Rep.get (h : Rep n a V m) (hi : i ∈ V) : val n a i = m i :=
  (h.eq _ (h.fit _ hi)).trans (if_pos hi)
theorem Rep.absent (h : Rep n a V m) (hi : i < 2^n) (hv : i ∉ V) : val n a i = 0 :=
  (h.eq _ hi).trans (if_neg hv)

theorem rep_zero (h : Fit n V) : Rep n zero V (fun _ => 0) :=
  ⟨valid_zero _,h,by simp [trim]⟩

end WM.Route.Tally
