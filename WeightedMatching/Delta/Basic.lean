import WeightedMatching.Node.Snapshot

/-! An edit consists of two ordered lists of edges. All deletions are
performed before any insertion. Every intermediate edge set is a subset
of the source or of the target. -/
namespace WM.Delta
open Finset
open Layer (Arc SetE)
noncomputable section
abbrev Edits := List Arc × List Arc
def cost (p : Edits) := p.1.length+p.2.length
def empty : Edits := ([],[])
def remove (e : Arc) : Edits := ([e],[])
def insertOne (e : Arc) : Edits := ([],[e])
def join (p q : Edits) : Edits := (p.1++q.1,p.2++q.2)
def rename (f : Arc → Arc) (p : Edits) := (p.1.map f,p.2.map f)

structure Valid (E F : SetE) (p : Edits) : Prop where
  old : p.1.Nodup
  new : p.2.Nodup
  left : p.1.toFinset ⊆ E
  right : p.2.toFinset ⊆ F
  remain : E \ p.1.toFinset=F \ p.2.toFinset

variable {E F H K : SetE} {e : Arc} {p q : Edits} {f : Arc → Arc} {a b : List Arc}
theorem unchanged (E : SetE) : Valid E E empty := by
  refine ⟨by simp [empty],by simp [empty],by simp [empty],by simp [empty],rfl⟩
theorem delete (he : e ∈ E) : Valid E (E.erase e) (remove e) := by
  refine ⟨by simp [remove],by simp [remove],by simp [remove,he],by simp [remove],?_⟩
  ext x; simp [remove,and_comm]
theorem add (he : e ∉ E) : Valid E (insert e E) (insertOne e) := by
  refine ⟨by simp [insertOne],by simp [insertOne],by simp [insertOne],by simp [insertOne],?_⟩
  ext x; by_cases hh : x=e
  · simp [insertOne,hh,he]
  · simp [insertOne,hh]
theorem Valid.final (h : Valid E F p) : E \ p.1.toFinset ∪ p.2.toFinset=F :=
  h.remain ▸ sdiff_union_of_subset h.right
theorem Valid.disjoint (h : Valid E F p) : Disjoint (E \ p.1.toFinset) p.2.toFinset := by
  rw [h.remain]; exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
theorem Valid.delete_mem (h : Valid E F p) {e : Arc} (he : e ∈ p.1) : e ∈ E :=
  h.left (List.mem_toFinset.mpr he)
theorem Valid.insert_mem (h : Valid E F p) {e : Arc} (he : e ∈ p.2) : e ∈ F :=
  h.right (List.mem_toFinset.mpr he)
theorem Valid.rename (h : Valid E F p) (hf : Function.Injective f) :
    Valid (E.image f) (F.image f) (rename f p) := by
  have hs (l : List Arc) : (l.map f).toFinset=l.toFinset.image f := by ext; simp
  refine ⟨h.old.map hf,h.new.map hf,?_,?_,?_⟩ <;> simp only [Delta.rename,hs]
  · exact image_subset_image h.left
  · exact image_subset_image h.right
  · rw [← image_sdiff _ _ hf,← image_sdiff _ _ hf,h.remain]

theorem combine (hd : Disjoint E H) (ha : a.toFinset ⊆ E) (hb : b.toFinset ⊆ H)
    (na : a.Nodup) (nb : b.Nodup) : (a++b).Nodup ∧ (a++b).toFinset ⊆ E ∪ H ∧
    (E ∪ H) \ (a++b).toFinset=(E \ a.toFinset) ∪ (H \ b.toFinset) := by
  have he (x : Arc) (hx : x ∈ a) := ha (List.mem_toFinset.mpr hx)
  have hh (x : Arc) (hx : x ∈ b) := hb (List.mem_toFinset.mpr hx)
  refine ⟨List.nodup_append.mpr ⟨na,nb,fun x hx _ hy e =>
    disjoint_left.mp hd (he x hx) (e.symm ▸ hh _ hy)⟩,?_,?_⟩
  · simpa only [List.toFinset_append] using union_subset_union ha hb
  ext x
  have hd' : x ∈ E → x ∈ H → False := fun hx => disjoint_left.mp hd hx
  have h1 := he x; have h2 := hh x
  simp only [mem_union,mem_sdiff,List.mem_toFinset,List.mem_append]
  tauto

theorem Valid.join (h : Valid E F p) (k : Valid H K q)
    (ho : Disjoint E H) (hn : Disjoint F K) : Valid (E ∪ H) (F ∪ K) (join p q) := by
  obtain ⟨ha,hb,hc⟩ := combine ho h.left k.left h.old k.old
  obtain ⟨hd,he,hf⟩ := combine hn h.right k.right h.new k.new
  refine ⟨ha,hd,hb,he,?_⟩
  simp only [Delta.join,hc,hf,h.remain,k.remain]
@[simp] theorem cost_join (p q : Edits) : cost (join p q)=cost p+cost q := by
  simp only [cost,join,List.length_append]; omega
@[simp] theorem cost_rename (f : Arc → Arc) (p : Edits) : cost (rename f p)=cost p := by simp [cost,rename]
end
end WM.Delta
