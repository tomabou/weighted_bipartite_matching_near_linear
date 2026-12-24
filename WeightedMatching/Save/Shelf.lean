import WeightedMatching.Gain.Programs
import WeightedMatching.Save.Decision
namespace WM.Save
open Route.Refine Route.Cut Finset
open Trie (T put)
open Gain (price)
open Route (Verts)
noncomputable section

abbrev Gains := T ℝ
abbrev Book := List ℕ × ℝ × ℝ
abbrev Shelf := Labels × T Book
def idle : Shelf := (.empty,.empty)
def entry (n : ℕ) (s : Shelf) (i : ℕ) := Trie.lookup n s.2 i ([],0,0)
def tag (n : ℕ) (s : Shelf) (v : ℕ) := Route.Refine.read n s.1 v
def owner (u i : ℕ) := if u=0 then i else u-1
def amount (n : ℕ) (g : Gains) (V : Verts) := ∑ v ∈ V, price n g v
def sum (n : ℕ) (g : Gains) (l : List ℕ) := (l.map (price n g)).sum
def write (n : ℕ) (s : Shelf) (i u : ℕ) (l : List ℕ) (a : Book) : Shelf :=
  (assign n s.1 u l,put n s.2 (i,a))
def clear (n : ℕ) (s : Shelf) (i : ℕ) (t : ℝ) :=
  write n s i 0 (entry n s i).1 ([],0,t)
def push (n : ℕ) (g : Gains) (s : Shelf) (i : ℕ) (l : List ℕ) :=
  let a := entry n s i
  write n s i (i+1) l (l++a.1,sum n g l+a.2.1,a.2.2)
def ready (n : ℕ) (g : Gains) (a : Slot) (x : Book) :=
  x.1.Nodup ∧ x.1.toFinset=a.1 ∧ x.2.1=amount n g a.1 ∧ x.2.2=a.2
structure Rep (X : Verts) (n : ℕ) (g : Gains) (c : Cache) (s : Shelf) : Prop where
  fit : Route.Tally.Fit n X
  proper : ∀ i < 2^n, (c i).1 ⊆ X
  exact : ∀ i < 2^n, ready n g (c i) (entry n s i)
  bounds : ∀ v ∈ X, tag n s v ≤ 2^n
  back : ∀ v ∈ X, ∀ i < 2^n, tag n s v=i+1 ↔ v ∈ (c i).1

variable {X : Verts} {n i j v u : ℕ} {c : Cache} {g : Gains} {s : Shelf} {l : List ℕ}
  {a : Book}
theorem sum_eq (n : ℕ) (g : Gains) (hl : l.Nodup) : sum n g l=amount n g l.toFinset :=
  (List.sum_toFinset _ hl).symm
theorem idle_ok (hf : Route.Tally.Fit n X) (g : Gains) : Rep X n g empty idle := by
  refine ⟨hf,?_,?_,?_,?_⟩ <;> simp [empty,blank,idle,entry,ready,amount,tag,Route.Refine.read,Trie.lookup]

theorem entry_write (hi : i < 2^n) (hj : j < 2^n) (s : Shelf) (u : ℕ) (l : List ℕ) (a : Book) :
    entry n (write n s i u l a) j=if j=i then a else entry n s j :=
  Route.Panel.lookup_put _ _ _ hi hj
theorem tag_write (hl : Trie.Fits n l) (hv : v < 2^n) (s : Shelf) (i u : ℕ) (a : Book) :
    tag n (write n s i u l a) v=if v ∈ l then u else tag n s v := read_assign hl hv _ _

namespace Rep
variable (h : Rep X n g c s)
include h
theorem row (hi : i < 2^n) :
    (entry n s i).1.Nodup ∧ (entry n s i).1.toFinset=(c i).1 := ⟨(h.exact _ hi).1,(h.exact _ hi).2.1⟩
theorem amount (hi : i < 2^n) : (entry n s i).2.1=Save.amount n g (c i).1 := (h.exact _ hi).2.2.1
theorem cost (hi : i < 2^n) : (entry n s i).2.2=(c i).2 := (h.exact _ hi).2.2.2
theorem member (hi : i < 2^n) (v : ℕ) : v ∈ (entry n s i).1 ↔ v ∈ (c i).1 := by
  rw [← List.mem_toFinset,(h.row hi).2]
theorem fits (hi : i < 2^n) : Trie.Fits n (entry n s i).1 :=
  fun _ hv => h.fit _ (h.proper _ hi ((h.member hi _).mp hv))
theorem unique (hv : v ∈ X) (hi : i < 2^n) (hj : j < 2^n)
    (ha : v ∈ (c i).1) (hb : v ∈ (c j).1) : i=j :=
  Nat.succ.inj (((h.back v hv i hi).mpr ha).symm.trans ((h.back v hv j hj).mpr hb))

theorem clear (hi : i < 2^n) (t : ℝ) :
    Rep X n g (change c (reset i t)) (Save.clear n s i t) := by
  rw [reset_eq,Save.clear]
  refine ⟨h.fit,?_,?_,?_,?_⟩
  · intro j hj; by_cases he : j=i
    · subst j; simp
    rw [Function.update_of_ne he]; exact h.proper _ hj
  · intro j hj; rw [entry_write hi hj]; by_cases he : j=i
    · subst j; simp [ready,Save.amount]
    rw [Function.update_of_ne he,if_neg he]; exact h.exact _ hj
  · intro v hv; rw [tag_write (h.fits hi) (h.fit _ hv)]
    split; exact Nat.zero_le _; exact h.bounds _ hv
  · intro v hv j hj
    simp only [tag_write (h.fits hi) (h.fit _ hv),h.member hi]
    by_cases he : j=i
    · subst j; rw [Function.update_self]
      by_cases hm : v ∈ (c i).1 <;> simp [hm,h.back _ hv _ hi]
    rw [Function.update_of_ne he]; split
    · next hm => simp [show v ∉ (c j).1 from fun hj' => he (h.unique hv hj hi hj' hm)]
    · exact h.back _ hv _ hj

end Rep
end
end WM.Save
