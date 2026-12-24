import WeightedMatching.Partition.Program

/-! Two types of change records for a level of the decremental tree.
Only the second pair can trigger deletions and insertions in the child. -/
namespace WM.Track
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE Arc)
open Save (amount countAt lit Gains Cache Shelf onList bill)
open Partition (weight)
noncomputable section

structure Scene where
  H : SetE
  Z : Verts
  g : Gains
structure Place where
  r : Owners
  c : Cache
abbrev State := Partition.State × Shelf
abbrev Log := (List ℕ × List ℕ) × List ℕ × List ℕ
abbrev Result := State × Log
def nil : Log := (([],[]),[],[])
def combine (l u : Log) : Log := ((l.1.1++u.1.1,l.1.2++u.1.2),l.2.1++u.2.1,l.2.2++u.2.2)
def localSize (B : Base) (l : Log) := bill (weight B) l.1.1 + l.1.2.length
def small (l : Log) := l.2.1.length+l.2.2.length
def size (B : Base) (l : Log) := localSize B l+small l
def funds (B : Base) (n : ℕ) (p : Place) :=
  8*reserve B.X p.r (weight B)+Save.bank n (weight B) p.c
def credit (B : Base) (k n : ℕ) (a : Scene) (p : Place) :=
  (Save.allowance k+1)*Save.risk B.X a.Z p.r+Save.stamp k n p.c
def quota (k n : ℕ) := (Save.allowance k+1)*(n+1)
def packet (B : Base) (n : ℕ) (a : Scene) (p : Place) (i : ℕ) :=
  (Partition.data B n a.H a.Z p.r a.g i,amount n a.g (p.c i).1,(p.c i).2)
open scoped Classical in
def location (p : Place) (v : ℕ) :=
  if h : ∃ i, v ∈ (p.c i).1 then Classical.choose h else p.r v

structure Valid (B : Base) (k n : ℕ) (a : Scene) (p : Place) (x : State) : Prop where
  rows : Partition.Rep B n a.H a.Z p.r a.g x.1
  cache : Save.Valid B k a.H a.Z p.r p.c
  shelf : Save.Rep B.X n a.g p.c x.2
  sub : a.H ⊆ B.E
  marks : a.Z ⊆ B.X

structure Fits (B : Base) (n : ℕ) (l : Log) : Prop where
  touch : onList B.X l.1.1
  rows : Trie.Fits n l.1.2
  edges : Trie.Fits n l.2.1
  points : onList B.X l.2.2

structure Frame (B : Base) (n : ℕ) (a : Scene) (p : Place) (d : Scene) (q : Place) (l : Log) : Prop
    extends Fits B n l where
  more : a.Z ⊆ d.Z
  owner : ∀ v ∈ B.X, v ∉ l.1.1 → q.r v=p.r v ∧ location q v=location p v
  data : ∀ i, i ∉ l.1.2 → packet B n d q i=packet B n a p i
  sparse : ∀ i, i ∉ l.2.1 → (lit a.Z p.r i ↔ lit d.Z q.r i) ∧ (q.c i).2=(p.c i).2 ∧
    ∀ v ∈ a.Z, p.r v=i → q.r v=i
  moved : ∀ v ∈ a.Z, v ∉ l.2.2 → q.r v=p.r v

variable {B : Base} {n k i v : ℕ} {a d f : Scene} {p q r : Place} {x : State} {l u : Log}

@[simp] theorem local_nil (B : Base) : localSize B nil=0 := rfl
@[simp] theorem small_nil : small nil=0 := rfl
@[simp] theorem size_nil (B : Base) : size B nil=0 := rfl
@[simp] theorem local_combine (B : Base) (l u : Log) :
    localSize B (combine l u)=localSize B l+localSize B u := by simp [localSize,combine]; omega
@[simp] theorem small_combine (l u : Log) : small (combine l u)=small l+small u := by
  simp [small,combine]; omega
@[simp] theorem size_combine (B : Base) (l u : Log) :
    size B (combine l u)=size B l+size B u := by rw [size,local_combine,small_combine,size,size]; omega
theorem fits_append {u v : List ℕ} (h : Trie.Fits n u) (j : Trie.Fits n v) : Trie.Fits n (u++v) :=
  fun i hi => (List.mem_append.mp hi).elim (h i) (j i)
theorem Fits.combine (h : Fits B n l) (j : Fits B n u) : Fits B n (Track.combine l u) :=
  ⟨h.touch.append j.touch,fits_append h.rows j.rows,fits_append h.edges j.edges,h.points.append j.points⟩
theorem reflexive (B : Base) (n : ℕ) (a : Scene) (p : Place) : Frame B n a p a p nil :=
  ⟨by constructor <;> simp [nil,onList,Trie.Fits],Subset.rfl,fun _ _ _ => ⟨rfl,rfl⟩,
    fun _ _ => rfl,fun _ _ => ⟨Iff.rfl,rfl,fun _ _ h => h⟩,fun _ _ _ => rfl⟩

theorem Frame.trans (h : Frame B n a p d q l) (j : Frame B n d q f r u) :
    Frame B n a p f r (combine u l) := by
  refine ⟨j.toFits.combine h.toFits,h.more.trans j.more,?_,?_,?_,?_⟩
  · intro v hv hn
    simp only [combine,List.mem_append,not_or] at hn
    obtain ⟨he,ht⟩ := h.owner v hv hn.2; obtain ⟨he',ht'⟩ := j.owner v hv hn.1
    exact ⟨he'.trans he,ht'.trans ht⟩
  · intro i hi; simp only [combine,List.mem_append,not_or] at hi
    exact (j.data _ hi.1).trans (h.data _ hi.2)
  · intro i hi; simp only [combine,List.mem_append,not_or] at hi
    obtain ⟨ha,hb,hc⟩ := h.sparse _ hi.2
    obtain ⟨hd,he,hf⟩ := j.sparse _ hi.1
    exact ⟨ha.trans hd,he.trans hb,fun v hv hm => hf v (h.more hv) (hc v hv hm)⟩
  · intro v hv hn; simp only [combine,List.mem_append,not_or] at hn
    exact (j.moved v (h.more hv) hn.1).trans (h.moved v hv hn.2)

theorem location_eq (h : Save.HeldBy p.c p.r v i) : location p v=i := by
  unfold location; split
  · next he => exact h.2 _ (Classical.choose_spec he)
  · next he => exact (h.1.resolve_right (fun hm => he ⟨_,hm⟩)).symm
theorem Valid.holder (h : Valid B k n a p x) (hv : v ∈ B.X) :
    Save.HeldBy p.c p.r v (Save.owner (Save.tag n x.2 v) (p.r v)) :=
  h.shelf.holder h.cache.toShape h.marks h.rows.fit hv
theorem Valid.location (h : Valid B k n a p x) (hv : v ∈ B.X) :
    Track.location p v=Save.owner (Save.tag n x.2 v) (p.r v) :=
  location_eq (h.holder hv)
theorem Valid.fit (h : Valid B k n a p x) (hv : v ∈ B.X) : Track.location p v < 2^n := by
  rw [h.location hv]
  exact (h.holder hv).1.elim (fun he => he.symm ▸ h.rows.bound hv)
    (fun hm => h.rows.fit _ (((h.cache.rows _).host hm).name h.marks))

end
end WM.Track
