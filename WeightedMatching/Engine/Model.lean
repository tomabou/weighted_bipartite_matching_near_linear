import WeightedMatching.Desk.Costs

/-! Outer algorithm, independent of how the recursive implementation
is compiled. Coordinates and certificates occur only in the invariant.
At runtime there are the dynamic state, the forests and the edge table. -/
namespace WM.Engine
open Root
open Stage (Limits Fees Impl)
noncomputable section

structure Size where
  n : ℕ
  w : ℕ
  b : ℕ
  h : ℕ
  L : ℕ
  M : ℕ
  K : ℕ

/-- All runtime parameters except the fixed height. -/
abbrev Cfg := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℝ) × ℝ × ℝ
abbrev Memory (σ : Type) (h : ℕ) := σ × Desk.Mem h

namespace Size
variable (D : Size)
def F := Forest.colors D.b D.h
def t := Desk.unit D.b D.h D.K
def cfg (r : ℕ) : Cfg := ((D.n,D.w),(D.b,r),(D.L,D.M),(D.K,D.M),D.K,D.t)
def limits : Limits := ⟨D.n,D.L,D.M,5*(Ruler.size D.L:ℝ),D.w,D.b,0,D.h⟩
def budget := Scale.stopBound D.L D.M D.K
abbrev layout (G : Graph) := Layout G D.n D.w D.L D.M D.K
abbrev account (G : Graph) (j r : ℕ) :=
  Batch.Account (Scale.bipartite G) D.L D.M D.K D.F j r
abbrev desk (G : Graph) := @Desk.Rep G D.w D.b D.h D.t
abbrev good (G : Graph) := Scale.Valid (Scale.bipartite G) D.M D.K

def cost := Forest.bill D.w D.b D.h + 1
def credit (v : ℕ) := D.cost*v
def initial (f : Fees) :=
  D.credit f.startup + (D.cost+5000*(D.n+D.w+1))*(D.M+1)
def finish := (151*D.w+250)*D.M+100
def report := 5*D.cost+1400*D.w+3000*D.L+5000
def replay (f : Fees) := D.cost*(2*f.edge+4*f.change)+800
def price (f : Fees) := D.report+D.replay f
def query (f : Fees) := D.cost*f.ask + D.report + 100*D.cost+3000
def total (f : Fees) :=
  D.initial f + (D.query f+40)*D.budget + D.finish + D.price f*(D.F.card*D.budget) + 1000

theorem cost_ge : 1≤D.cost := Nat.succ_pos _
theorem credit_le {u v k z : ℕ} (h : u+v+k≤z) :
    u+Forest.bill D.w D.b D.h*v+D.credit k ≤ D.credit z := by
  have := Nat.mul_le_mul_left D.cost h
  unfold credit cost at *
  simp only [mul_add,add_mul,one_mul] at *
  omega
end Size

variable {A σ : Type}
structure Ready (D : Size) (G : Graph) (f : Fees) (P : Impl A σ) (a : A)
    (R : Stage.Inv σ) : Prop where
  layout : D.layout G
  ports : 0<D.b
  existsSpec : ∃ k, k≤(D.K:ℝ) ∧ Stage.Spec D.limits f k P a R

def Live (D : Size) (G : Graph) (R : Stage.Inv σ) (j r : ℕ) (x : Memory σ D.h) (v : ℕ) :=
  ∃ S u s g, D.account G j r S u ∧ D.desk G S u s x.2 ∧
    Priced G D.n S g ∧ R (Root.image G.r S) g s x.1 v

variable {D : Size} {G : Graph} {f : Fees} {P : Impl A σ} {a : A} {R : Stage.Inv σ} {j r v : ℕ}
  {x : Memory σ D.h}

theorem Ready.setup (e : Ready D G f P a R) :
    Scale.Setup (Scale.bipartite G) D.L D.M D.K := Root.Layout.setup e.layout
theorem Ready.places (e : Ready D G f P a R) : Places G D.w := Root.Layout.places e.layout
theorem Ready.count (e : Ready D G f P a R) : 0<D.F.card := Desk.count e.ports _
theorem Ready.edges (e : Ready D G f P a R) : G.edges.length≤D.M := by
  have := e.setup.card; rw [Scale.size_edges] at this; exact this
theorem Ready.order (e : Ready D G f P a R) (hp : ∃ E, Perfect G E)
    (hx : Live D G R j r x v) : j<D.budget ∧ r≤D.F.card*j := by
  obtain ⟨_,_,_,_,hc,_⟩ := hx
  exact ⟨(Scale.matching_iteration hp e.setup hc.reach).1,hc.count e.setup⟩

end
end WM.Engine
