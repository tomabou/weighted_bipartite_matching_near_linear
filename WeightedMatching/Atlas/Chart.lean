import WeightedMatching.Atlas.Address
namespace WM.Atlas
open Route.Refine Finset
open Layer (Base Arc SetE L R)
open Track (Scene Place)
open Canopy (Ladder profile)
open Scale (Vec indicator)
open Route (Verts)
open Lift (Net Diagram)
noncomputable section

def ends : Tree.Ends Arc ℕ := ⟨L,R⟩
def cost (e : Arc) := wt e.1
def net (E : SetE) : Net Arc ℕ := ⟨E,ends,Prod.snd,cost⟩
structure Chart where
  B : Base
  n : ℕ
  k : ℕ
  h : ℕ
  a : Scene
  p : Ladder

namespace Chart
variable (C : Chart)
def here (i : ℕ) := (C.p i).r
def slot (i j : ℕ) := (C.p i).c j
def active (i j : ℕ) := Save.lit C.a.Z (C.here i) j
def current (i j : ℕ) := fiber C.B.X (C.here i) j
def past (i j : ℕ) := Save.stored C.B.X C.a.Z (C.here i) j (C.slot i j)
def capacity (i j : ℕ) := Save.cut C.B C.a.H (C.here i) j
def t (i j : ℕ) := (C.slot i j).2
def direct (i j : ℕ) := i=0 ∧ j ∉ C.B.X
instance (i j : ℕ) : Decidable (C.direct i j) := by unfold direct; infer_instance
def live (i j : ℕ) := if C.direct i j then ({j} : Verts) else C.current i j
def saved (i j : ℕ) := if C.direct i j then ({j} : Verts) else C.past i j
def top := root C.h C.n
def nodes := grid C.h C.n
def key := addr C.n
def leaf (v : ℕ) := if v<2^C.n then v else C.top
def atNode {A : Type} (f : ℕ → ℕ → A) (v : ℕ) := f (high C.n v) (low C.n v)
def line := profile C.h C.p
def father (i j : ℕ) :=
  if i+1<C.h ∧ j ∈ names C.B.X (C.here i) then
    C.key (i+1) (Tower.parent C.B.X C.line i j)
  else C.top
def diagram (F : SetE) (b : Vec ℕ) (r : ℝ) : Diagram Arc ℕ ℕ where
  G := net (C.a.H ∪ F)
  H := C.a.H
  F := F
  nodes := C.nodes
  root := C.top
  parent := C.atNode C.father
  leaf := C.leaf
  cur := C.atNode fun i j => indicator (C.live i j)
  saved := C.atNode fun i j => indicator (C.saved i j)
  t := C.atNode C.t
  base := b
  fixed := r

structure Sound : Prop where
  height : 0<C.h
  vertices : Route.Tally.Fit C.n C.B.X
  sub : C.a.H ⊆ C.B.E
  marks : C.a.Z ⊆ C.B.X
  names : ∀ i<C.h, Route.Tally.Fit C.n (Route.Refine.names C.B.X (C.here i))
  cache : ∀ i<C.h, Save.Valid C.B C.k C.a.H C.a.Z (C.here i) (C.p i).c
  base : C.here 0=id
  nested : Tower.Nested C.B.X C.line

variable {C} {i j v u : ℕ}
theorem level (hi : i<C.h) : Tower.level C.line i=C.here i := Canopy.level_eq _ hi
theorem at_key {A : Type} (hj : j<2^C.n) (f : ℕ → ℕ → A) (i : ℕ) :
    C.atNode f (C.key i j)=f i j := by simp only [key,atNode,hi_addr hj,lo_addr hj]
theorem key_zero (C : Chart) (j : ℕ) : C.key 0 j=j := addr_zero _ _
theorem key_mem (hi : i<C.h) (hj : j<2^C.n) : C.key i j ∈ C.nodes := mem hi hj
theorem key_lt (hi : i<C.h) (hj : j<2^C.n) : C.key i j < C.top := node_lt hi hj

namespace Sound
variable (h : C.Sound)
include h
theorem fit (hi : i<C.h) (hv : v ∈ C.B.X) : C.here i v < 2^C.n := h.names _ hi _ (name _ hv)
theorem parent (hi : i+1<C.h) (hv : v ∈ C.B.X) :
    Tower.parent C.B.X C.line i (C.here i v)=C.here (i+1) v := by
  have := h.nested i v hv
  rw [level (Nat.lt_of_succ_lt hi),level hi] at this; exact this
theorem father (_hi : i<C.h) (hv : v ∈ C.B.X) :
    C.father i (C.here i v)=
      if i+1<C.h then C.key (i+1) (C.here (i+1) v) else C.top := by
  rw [Chart.father]
  by_cases he : i+1<C.h
  · rw [if_pos ⟨he,name _ hv⟩,h.parent he hv,if_pos he]
  · simp [he]
theorem father_bound (_hi : i<C.h) (j : ℕ) : C.father i j ≤ C.top := by
  rw [Chart.father]; split
  · next he =>
    obtain ⟨v,hv,rfl⟩ := mem_names.mp he.2
    rw [h.parent he.1 hv]
    exact (key_lt he.1 (h.fit he.1 hv)).le
  · exact le_rfl
theorem direct_out (hd : C.direct i j) : j ∉ Route.Refine.names C.B.X (C.here i) := by
  obtain ⟨rfl,hj⟩ := hd; simp [h.base,Route.Refine.names,hj]
end Sound
end Chart

def chart (B : Base) (D n k : ℕ) (a : Scene) (p : Ladder) : Chart := ⟨B,n,k,Canopy.height D,a,p⟩
theorem sound {B : Base} {D n k N v : ℕ} {a : Scene} {p : Ladder} {x : Canopy.Device}
    (h : Canopy.Valid B D n k N a p x v) : (chart B D n k a p).Sound :=
  ⟨Nat.succ_pos _,h.limits.vertices,h.zero.sub,h.zero.marks,fun i hi => (h.levels i hi).rows.fit,
    fun i hi => (h.levels i hi).cache,h.base,h.nested⟩

end
end WM.Atlas
