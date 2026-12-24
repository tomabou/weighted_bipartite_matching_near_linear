import WeightedMatching.Atlas.Rename
namespace WM.Atlas
open Route.Refine Finset Scale
open Layer (Arc SetE L R)
noncomputable section

def bridge (v w : ℕ) (t : ℝ) : Arc := ((2*v,v,w,0),t)
def copy (b : Vec ℕ) (e : Arc) : Arc :=
  ((2*Layer.key e+1,L e,R e,cost e-(b (L e)-b (R e))),e.2)

namespace Chart
variable (C : Chart)
def tree := C.nodes.filter (fun u => 0<C.atNode C.t u)
def arc (u : ℕ) := bridge u (C.atNode C.father u) (C.atNode C.t u)
def links := C.tree.image C.arc
def children (F : SetE) (b : Vec ℕ) := C.links ∪ F.image (copy b)

variable {C} {i j v u : ℕ} {F : SetE} {b : Vec ℕ} {r : ℝ}
@[simp] theorem tree_eq (C : Chart) (F : SetE) (b : Vec ℕ) (r : ℝ) :
    (C.diagram F b r).tree=C.tree := rfl
@[simp] theorem mem_tree : u ∈ C.tree ↔ u ∈ C.nodes ∧ 0<C.atNode C.t u := mem_filter
theorem arc_inj (C : Chart) : Function.Injective C.arc := fun _ _ h => congrArg L h
@[simp] theorem arc_key (C : Chart) (u : ℕ) : Layer.key (C.arc u)=2*u := rfl
@[simp] theorem arc_src (C : Chart) (u : ℕ) : L (C.arc u)=u := rfl
@[simp] theorem arc_dst (C : Chart) (u : ℕ) : R (C.arc u)=C.atNode C.father u := rfl
@[simp] theorem arc_weight (C : Chart) (u : ℕ) : (C.arc u).2=C.atNode C.t u := rfl
@[simp] theorem copy_key (b : Vec ℕ) (e : Arc) : Layer.key (copy b e)=2*Layer.key e+1 := rfl
@[simp] theorem copy_src (b : Vec ℕ) (e : Arc) : L (copy b e)=L e := rfl
@[simp] theorem copy_dst (b : Vec ℕ) (e : Arc) : R (copy b e)=R e := rfl
@[simp] theorem copy_weight (b : Vec ℕ) (e : Arc) : (copy b e).2=e.2 := rfl
theorem copy_inj (b : Vec ℕ) : Function.Injective (copy b) := by
  rintro ⟨⟨i,l,r,x⟩,w⟩ ⟨⟨j,u,v,y⟩,z⟩ h
  simp only [copy,Layer.key,L,R,number,src,dst,cost,wt,Prod.mk.injEq] at h
  obtain ⟨⟨hi,rfl,rfl,hz⟩,rfl⟩ := h
  rw [show i=j by omega,show x=y by linarith]
theorem copy_disjoint (C : Chart) (F : SetE) (b : Vec ℕ) :
    Disjoint C.links (F.image (copy b)) := by
  refine disjoint_left.mpr fun e he hf => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨f,_,hh⟩ := mem_image.mp hf
  have := congrArg Layer.key hh
  rw [arc_key,copy_key] at this; omega
theorem mem_arc (C : Chart) (u : ℕ) : C.arc u ∈ C.links ↔ u ∈ C.tree :=
  ⟨fun h => by obtain ⟨i,hi,he⟩ := mem_image.mp h; exact C.arc_inj he ▸ hi,mem_image_of_mem _⟩
theorem list_eq (hm : C.Marked F) (b : Vec ℕ) (r : ℝ) :
    listOf (C.diagram F b r)=C.children F b := by
  have he (e : Arc) (he : e ∈ F) : encode (C.diagram F b r) (.inr e)=copy b e := by
    change ((2*Layer.key e+1,C.leaf (L e),C.leaf (R e),cost e-(b (L e)-b (R e))),e.2)=_
    rw [leaf,leaf,if_pos (hm.fit _ he).1,if_pos (hm.fit _ he).2]; rfl
  ext e; rw [listOf,mem_image,children,mem_union,links,mem_image,mem_image]
  constructor
  · rintro ⟨i|f,hi,rfl⟩
    · exact .inl ⟨i,inl_mem_disjSum.mp hi,rfl⟩
    · have hf := inr_mem_disjSum.mp hi; exact .inr ⟨f,hf,(he _ hf).symm⟩
  · rintro (⟨i,hi,rfl⟩|⟨f,hf,rfl⟩)
    · exact ⟨.inl i,inl_mem_disjSum.mpr hi,rfl⟩
    · exact ⟨.inr f,inr_mem_disjSum.mpr hf,he _ hf⟩

theorem count (h : C.Sound) (F : SetE) (b : Vec ℕ) :
    (C.children F b).card ≤ C.h*C.a.Z.card+F.card := by
  rw [children,card_union_of_disjoint (copy_disjoint ..),links,card_image_of_injective _ C.arc_inj,
    card_image_of_injective _ (copy_inj _)]
  exact Nat.add_le_add_right (h.tree_card F b 0) _
theorem keys (hm : C.Marked F) (hf : Keyed F) (b : Vec ℕ) : Keyed (C.children F b) := by
  rw [← list_eq hm b 0]; exact Atlas.keys hf
end Chart
end
end WM.Atlas
