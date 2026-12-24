import WeightedMatching.Node.Programs
namespace WM.Node
open Canopy (Stack Ladder Device)
open Layer (Base)
open Track (Scene)
open Atlas (Chart chart)
noncomputable section

abbrev Record := ℝ × ℝ × ℕ
def record (d : Data) : Record := (cap d.1,value d.1,d.2)
def row (C : Chart) (u : ℕ) := record (datum C u)

structure Snapshot (C : Chart) (x : Stack) : Prop where
  read : ∀ u ∈ C.nodes, record (inspect C.n C.h x u)=row C u
  bound : ∀ u ∈ C.nodes, parent C u ≤ C.top
  active : ∀ u ∈ C.nodes, 0<C.value u → C.lit u

structure Revision (C K : Chart) (x y : Stack) (l : Notify.Log) : Prop where
  n : K.n=C.n
  h : K.h=C.h
  room : C.top < 2^Atlas.next C.n
  old : Snapshot C x
  new : Snapshot K y
  read : ∀ u ∈ K.nodes, inspect C.n C.h y u=datum K u
  frame : Notify.Frame C K l

variable {B : Base} {n k D N t v w time u : ℕ} {a d : Scene} {p q : Ladder} {x y : Device}
  {C K : Chart} {l : Notify.Log} {s z : Stack} {vs : List ℕ} {g : Save.Gains}

theorem snapshot (hx : Canopy.Valid B D n k N a p x v) : Snapshot (chart B D n k a p) x.2.2 := by
  have h := Atlas.sound hx
  refine ⟨fun _ hu => congrArg record (correct h hx.levels hu),?_,?_⟩
  · intro u hu; rw [parent]; split
    · exact le_rfl
    · exact h.father_bound (Atlas.in_grid.mp hu) _
  · exact fun _ hu => h.t_active (Atlas.in_grid.mp hu)

theorem snapshot_nil (B : Base) (D n k : ℕ) (g : Save.Gains) (vs : List ℕ) :
    Snapshot (chart B D n k (Scene.initial B g) (Canopy.seed vs)) [] := by
  let C := chart B D n k (Scene.initial B g) (Canopy.seed vs)
  have hoff : ∀ u, ¬C.lit u := by
    intro u hu
    obtain ⟨v,hv,_⟩ := Save.lit_iff.mp hu
    exact Finset.notMem_empty _ hv
  have he : ∀ u, row C u=(0,0,C.top) := by
    intro u
    obtain ⟨ha,hb,_⟩ := initial B n k D g vs u
    rw [row,datum,record,parent_off (hoff u)]
    exact Prod.ext ha (Prod.ext hb rfl)
  change Snapshot C []
  refine ⟨?_,fun u _ => (parent_off (hoff u)).le,?_⟩
  · intro u _; rw [he]
    simp [inspect,request,record,points,cap,value,Canopy.state,Canopy.entry,Machine.slot,Canopy.absent,
      Partition.get,Save.entry,Save.idle,Trie.lookup,Chart.top]
  · intro u _ hp
    exact False.elim (lt_irrefl _ (hp.trans_eq (initial B n k D g vs u).1))

theorem revised (hx : Canopy.Valid B D n k N a p x v)
    (hy : Canopy.Changed B D n k N a p v d q w t y time) :
    Revision (chart B D n k a p) (chart B D n k d q) x.2.2 y.2.2 (Notify.gather D n y) :=
  ⟨rfl,rfl,Atlas.upper hx.wide,snapshot hx,snapshot hy.valid,
    fun _ hu => correct (Atlas.sound hy.valid) hy.valid.levels hu,(Notify.receive hx hy).frame⟩

theorem opened (hy : Canopy.Opened B D n k N (Scene.initial B g) vs q w y time) :
    Revision (chart B D n k (Scene.initial B g) (Canopy.seed vs))
      (chart B D n k (Scene.initial B g) q) [] y.2.2 (Notify.gather D n y) :=
  ⟨rfl,rfl,Atlas.upper hy.valid.wide,snapshot_nil ..,snapshot hy.valid,
    fun _ hu => correct (Atlas.sound hy.valid) hy.valid.levels hu,(Notify.receive_initial hy).frame⟩

namespace Revision
variable (h : Revision C K s z l)
include h
theorem top : K.top=C.top := by rw [Chart.top,Chart.top,h.n,h.h]
theorem nodes : K.nodes=C.nodes := by rw [Chart.nodes,Chart.nodes,h.n,h.h]
theorem at_new (hu : u ∈ C.nodes) : inspect C.n C.h z u=datum K u := h.read u (h.nodes.symm ▸ hu)
theorem short (hu : u ∈ C.nodes) : u<2^Atlas.next C.n :=
  Nat.lt_trans (Finset.mem_range.mp hu) h.room
theorem stable (hu : u ∈ C.nodes) (hn : u ∉ l.2.1) : datum K u=datum C u :=
  same h.frame h.top hu hn
end Revision
end
end WM.Node
