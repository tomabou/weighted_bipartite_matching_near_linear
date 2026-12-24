import WeightedMatching.Delta.Basic
namespace WM.Delta
open Finset Scale
open Layer (Arc SetE)
open Canopy (Stack)
open Atlas (Chart bridge)
open Node (Snapshot Revision)
noncomputable section

def emit (u : ℕ) (a : Node.Record) : List Arc :=
  if decide (a.1≤0) then [] else [bridge u a.2.2 a.1]
def link (n h : ℕ) (x : Stack) (u : ℕ) := emit u (Node.record (Node.inspect n h x u))
def list (n h : ℕ) (x : Stack) (l : List ℕ) := l.flatMap (link n h x)
def links (n h : ℕ) (x y : Stack) (l : List ℕ) : Edits := (list n h x l,list n h y l)
def select (C : Chart) (l : List ℕ) := (l.filter fun u => decide (0<C.value u)).map C.arc

variable {C K : Chart} {x y : Stack} {l : List ℕ} {u : ℕ} {e : Arc} {w : Notify.Log}
theorem length (n h : ℕ) (x : Stack) (l : List ℕ) : (list n h x l).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    rw [list,List.flatMap_cons,List.length_append,← list,link,emit,List.length_cons]
    split <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem link_eq (hx : Snapshot C x) (hu : u ∈ C.nodes) :
    link C.n C.h x u=if 0<C.value u then [C.arc u] else [] := by
  rw [link,hx.read _ hu,emit]
  change (if decide (C.value u ≤ 0) then [] else [bridge u (Node.parent C u) (C.value u)])=_
  by_cases ht : 0<C.value u
  · rw [Node.parent_eq (hx.active u hu ht),if_pos ht,if_neg (by simpa using not_le.mpr ht)]; rfl
  · simp [ht,le_of_not_gt ht]

theorem list_eq (hx : Snapshot C x) (hl : Save.onList C.nodes l) :
    list C.n C.h x l=select C l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [list,List.flatMap_cons,link_eq hx (hl _ List.mem_cons_self),← list,
      ih (fun _ hm => hl _ (List.mem_cons_of_mem _ hm))]
    by_cases he : 0<C.value u <;> simp [select,he]

theorem member (hl : Save.onList C.nodes l) :
    e ∈ select C l ↔ e ∈ C.links ∧ Layer.L e ∈ l := by
  simp only [select,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨u,⟨hu,hp⟩,rfl⟩; exact ⟨(C.mem_arc _).mpr (Chart.mem_tree.mpr ⟨hl _ hu,hp⟩),hu⟩
  · rintro ⟨he,hm⟩; obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact ⟨u,⟨hm,(Chart.mem_tree.mp hu).2⟩,rfl⟩

theorem remain (hl : Save.onList C.nodes l) :
    e ∈ C.links \ (select C l).toFinset ↔ e ∈ C.links ∧ Layer.L e ∉ l := by
  rw [mem_sdiff,List.mem_toFinset,member hl]; tauto

theorem quiet (h : Revision C K x y w) (hn : Layer.L e ∉ w.2.2) :
    e ∈ C.links ↔ e ∈ K.links := by
  constructor
  · intro he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨hm,hp⟩ := Chart.mem_tree.mp hu
    have hs := h.frame.quiet _ hm hn
    refine mem_image.mpr ⟨u,Chart.mem_tree.mpr ⟨h.nodes.symm ▸ hm, 
      (show 0<C.value u from hp).trans_eq hs.same.symm⟩,?_⟩
    exact congrArg₂ (bridge u) (hs.parent (h.old.active _ hm hp)) hs.same
  · intro he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨hm,hp⟩ := Chart.mem_tree.mp hu
    have hm' : u ∈ C.nodes := h.nodes ▸ hm
    have hs := h.frame.quiet _ hm' hn
    have hp' : 0<C.value u := (show 0<K.value u from hp).trans_eq hs.same
    refine mem_image.mpr ⟨u,Chart.mem_tree.mpr ⟨hm',hp'⟩,?_⟩
    exact (congrArg₂ (bridge u) (hs.parent (h.old.active _ hm' hp')) hs.same).symm

theorem links_valid (h : Revision C K x y w) : Valid C.links K.links (links C.n C.h x y w.2.2) := by
  have hc : Save.onList C.nodes w.2.2 := h.frame.valid.changes
  have hk : Save.onList K.nodes w.2.2 := h.nodes.symm ▸ hc
  have he := list_eq h.new hk
  rw [h.n,h.h] at he
  rw [links,list_eq h.old hc,he]
  have hn := h.frame.valid.unique
  refine ⟨(hn.filter _).map C.arc_inj,(hn.filter _).map K.arc_inj,
    fun _ hm => ((member hc).mp (List.mem_toFinset.mp hm)).1,
    fun _ hm => ((member hk).mp (List.mem_toFinset.mp hm)).1,?_⟩
  ext e; simp only [remain hc,remain hk]
  exact and_congr_left (quiet h)

end
end WM.Delta
