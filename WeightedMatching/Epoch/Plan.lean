import WeightedMatching.Stage.Bottom

/-! One epoch of a recursive pricing structure. These parameters describe
the proof. Only n, d, k, N and j have to be passed to the code. -/
namespace WM.Epoch
open Stage
open Layer (Base SetE Arc)
open Canopy (height)
noncomputable section

structure Plan where
  D : ℕ
  n : ℕ
  k : ℕ
  m : ℕ
  mass : ℝ
  bits : ℕ
  d : ℕ
  last : ℕ
  N : ℕ
  j : ℕ

namespace Plan
variable (c : Plan)
def h := height c.D
def baseLoss := Sizing.loss c.D (c.n,c.k)
def initialSize := Robust.maxSize c.baseLoss c.k c.j
def cap := c.initialSize+c.j
def childSize := (2*c.h+1)*c.cap
def protectedLoss := 2*Robust.loss c.baseLoss c.k
def treeLoss := Ruler.loss c.D (c.n,c.k)
def loss (a : ℝ) := Lift.Diagram.loss c.treeLoss c.protectedLoss a
def parent : Limits := ⟨c.n,c.k,c.m,c.mass,c.bits,Cable.width c.h,c.d,c.last⟩
def child : Limits :=
  ⟨Atlas.next c.n,c.k,c.childSize,Atlas.amplification c.D*c.mass,c.bits,Cable.width c.h,c.d+1,c.last⟩
def allowed := Atlas.Bounded c.n c.k c.m c.mass

structure Sound : Prop where
  depth : c.d<c.last
  room : Cable.room c.bits c.n
  wide : Ruler.Wide c.D c.n c.k
  enough : 3*c.m+1≤c.N
  max : c.N≤Ruler.size c.k^2
  budget : 0<c.j
  spare : c.j≤c.N
  upper : c.mass≤(Ruler.size c.k:ℝ)^3

variable {c}
theorem loss_nn (c : Plan) {a : ℝ} (ha : 0≤a) : 0≤c.loss a := by
  unfold loss Lift.Diagram.loss; positivity
theorem Sound.fits (h : c.Sound) : Atlas.root c.h c.n < 2^Atlas.next c.n := Atlas.upper h.wide
theorem Sound.m_le (h : c.Sound) : c.m≤c.N := by have := h.enough; omega
theorem Sound.safe (h : c.Sound) {l : Wiring.Log} (hl : Wiring.Fine c.bits (Cable.width c.h) c.d l) :
    c.parent.safe l := hl.safe h.depth

theorem lower {l : Wiring.Log} (h : c.child.safe l) : c.parent.safe l := Wiring.Safe.lower h
theorem previous {l : Wiring.Log} (h : c.child.safe l) (s : Cable.Scene) :
    Wiring.applyLog l s c.d=s c.d := Wiring.Safe.under h s (Nat.lt_succ_self _)

variable (c)
def localRate := 1000000*(c.n+c.h+1)^2
def factor (f : Fees) := c.localRate*(f.change+1)
def smallRate (f : Fees) := 2*f.edge
def localCost (f : Fees) := c.factor f*(Canopy.assembleCost c.D c.n c.k+1)
def gainCost (f : Fees) := c.localCost f+c.localRate
def editCost (f : Fees) := 3*c.gainCost f + 2*smallRate f*Canopy.capacity c.D c.n c.k+f.edge
def priceCost := Sizing.fee c.D (c.n,c.k)*c.N^2/c.j
def prepare (f : Fees) :=
  c.priceCost+c.factor f*(Canopy.launchCost c.D c.n c.k c.N+4*c.N+10)+f.startup
def launch (f : Fees) := c.prepare f + (c.editCost f+100)*c.initialSize+500
def wipeCost (f : Fees) := 4000*(c.n+1)*(c.N+c.cap+1)+f.wipe
def resetCost (f : Fees) := (c.launch f+2*c.wipeCost f+10000)/c.j+1
def fees (f : Fees) : Fees :=
  ⟨c.launch f+1000,c.wipeCost f,c.editCost f+c.resetCost f+1000,c.gainCost f+1000,
    f.ask+4000*(c.n+c.h+1)⟩
theorem localRate_ge : 1000000*(c.n+c.h+1)≤c.localRate := by
  unfold localRate; ring_nf; omega
theorem rate_large : 1000000≤c.localRate := by have := c.localRate_ge; omega
theorem factor_ge (f : Fees) : c.localRate ≤ c.factor f :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
theorem gain_ge (f : Fees) : c.localRate ≤ c.gainCost f := Nat.le_add_left _ _
theorem reset_le (hc : c.Sound) (f : Fees) :
    c.launch f+2*c.wipeCost f+10000 ≤ c.j*c.resetCost f := by
  rw [resetCost,mul_comm c.j]
  exact ((Nat.div_lt_iff_lt_mul hc.budget).mp (Nat.lt_succ_self _)).le
end Plan

end
end WM.Epoch
