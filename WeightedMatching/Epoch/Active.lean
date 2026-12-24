import WeightedMatching.Epoch.Plan
namespace WM.Epoch
open Stage Finset
open Layer (Base SetE Arc L R)
open Canopy (Ladder Device)
open Atlas (Chart chart)
open Track (Scene)
open Save (Gains)
noncomputable section

abbrev Core (σ : Type) := (Device × Priority.Queue) × σ
abbrev Data := (ℕ × ℕ) × Delta.Prices
def Plan.args (c : Plan) (b : Delta.Prices) : Data := ((c.n,c.d),b)
def Plan.chart (c : Plan) (B : Base) (a : Scene) (p : Ladder) := Atlas.chart B c.D c.n c.k a p
def Plan.charge (c : Plan) (f : Fees) (B : Base) (a : Scene) (p : Ladder) (v : ℕ) :=
  c.factor f*Canopy.charge B c.D c.n p v+Plan.smallRate f*Canopy.reserveMarks B c.D c.n c.k a p

structure Space (a : Scene) (F : SetE) (u : ℕ) : Prop where
  marks : a.Z.card ≤ 2*u
  exceptions : F.card ≤ u

structure Ready (c : Plan) (B : Base) (a : Scene) (F : SetE) : Prop where
  bounds : c.allowed (a.H ∪ F)
  space : Space a F c.cap
  disjoint : Disjoint a.H F
  marked : ∀ e ∈ F, (L e ∈ a.Z ∨ L e ∉ B.X) ∧ (R e ∈ a.Z ∨ R e ∉ B.X)

structure Live {σ : Type} (c : Plan) (f : Fees) (R : Stage.Inv σ) (B : Base) (b : Delta.Prices)
    (a : Scene) (F : SetE) (s : Cable.Scene) (x : Core σ) (t : ℕ) (p : Ladder) (v : ℕ)
    (g : Gains) (w : ℕ) : Prop where
  ready : Ready c B a F
  valid : Canopy.Valid B c.D c.n c.k c.N a p x.1.1 v
  queue : Priority.Valid (c.chart B a p) x.1.2
  wires : Cable.Wired (c.chart B a p) F (Delta.price c.n b) (s c.d)
  flow : Flow.Carries (c.chart B a p) g
  child : R ((c.chart B a p).children F (Delta.price c.n b)) g s x.2 w
  paid : t=c.charge f B a p v+w

def Active {σ : Type} (c : Plan) (f : Fees) (R : Stage.Inv σ) (B : Base) (b : Delta.Prices)
    (a : Scene) (F : SetE) : Post (Core σ) := fun s x t =>
  ∃ p v g w, Live c f R B b a F s x t p v g w

variable {A σ : Type} {c : Plan} {B : Base} {a d : Scene} {p : Ladder} {F H : SetE} {b : Delta.Prices}
  {u v w t : ℕ} {x : Core σ} {g : Gains} {s z : Cable.Scene} {f : Fees} {R : Stage.Inv σ}
  {P : Impl A σ} {i : A} {loss : ℝ}
theorem Space.mono (h : Space a F u) (hv : u≤v) : Space a F v :=
  ⟨h.marks.trans (Nat.mul_le_mul_left _ hv),h.exceptions.trans hv⟩

namespace Ready
variable (h : Ready c B a F)
include h
theorem regular : Atlas.Regular c.n c.k (a.H ∪ F) := Atlas.Bounded.toRegular h.bounds
theorem ordinary : Atlas.Regular c.n c.k a.H := h.regular.sub subset_union_left
theorem markedAt (p : Ladder) : (c.chart B a p).Marked F :=
  ⟨fun e he => ⟨(h.regular.data e (mem_union_right _ he)).left,
    (h.regular.data e (mem_union_right _ he)).right⟩,
    h.marked,h.disjoint,fun e he => (h.regular.data e (mem_union_right _ he)).pos⟩
theorem allowed {y : Device} (hy : Canopy.Valid B c.D c.n c.k c.N a p y v) (b : Delta.Prices) :
    c.child.allowed ((c.chart B a p).children F (Delta.price c.n b)) := by
  apply (Atlas.child_bound hy (h.markedAt p) h.bounds _).weaken _ le_rfl
  have hu := Nat.mul_le_mul_left c.h h.space.marks
  have hv := h.space.exceptions
  change c.h*a.Z.card+F.card ≤ (2*c.h+1)*c.cap
  ring_nf at hu ⊢; omega
theorem erase (e : Arc) : Ready c B (a.erase e) F := by
  refine ⟨Atlas.Bounded.sub h.bounds (union_subset_union (erase_subset e a.H) Subset.rfl),
    ⟨h.space.marks,h.space.exceptions⟩,Disjoint.mono_left (erase_subset e a.H) h.disjoint,h.marked⟩
theorem raise (i : ℕ) (r : ℝ) : Ready c B (a.shift c.n i r) F :=
  ⟨h.bounds,⟨h.space.marks,h.space.exceptions⟩,h.disjoint,h.marked⟩
theorem mark {i : ℕ} (hu : Space (a.mark i) F c.cap) : Ready c B (a.mark i) F := by
  refine ⟨h.bounds,hu,h.disjoint,fun e he => ?_⟩
  exact ⟨(h.marked e he).1.imp_left mem_insert_of_mem,(h.marked e he).2.imp_left mem_insert_of_mem⟩
end Ready

theorem Live.active (h : Live c f R B b a F s x t p v g w) : Active c f R B b a F s x t :=
  ⟨p,v,g,w,h⟩
theorem Live.above (h : Live c f R B b a F s x t p v g w) (hs : Spec c.child f loss P i R)
    (hz : Wiring.Above s z c.d) : Live c f R B b a F z x t p v g w := by
  refine ⟨h.ready,h.valid,h.queue,?_,h.flow,hs.above h.child (fun j hj => hz _ (Nat.le_of_succ_le hj)),h.paid⟩
  rw [← hz c.d le_rfl]; exact h.wires
theorem Live.gains (h : Live c f R B b a F s x t p v g w) : x.1.1.2.1=a.g := h.valid.gains
theorem Live.bound (h : Live c f R B b a F s x t p v g w) : c.allowed (a.H ∪ F) := h.ready.bounds

end
end WM.Epoch
