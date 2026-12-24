import WeightedMatching.Roll.Theorem
import WeightedMatching.Growth.Tower

/-! A finite recursion of dynamic structures. The inner construction
parameter D is independent of the number of dynamic levels. -/
namespace WM.Chain
open Stage
open Epoch (Plan)
noncomputable section

abbrev Request := (ℕ × ℕ) × ℕ × ℕ
def req (p : Limits) : Request := ((p.n,p.k),p.m,p.d)
def term (D J r k : ℕ) := Sizing.root D k^(J*r)
def length (D J r : ℕ) (a : Request) := term D J r a.1.2
def capacity (D J r : ℕ) (a : Request) := 3*a.2.1+length D J r a+1
def plan (D J r : ℕ) (p : Limits) : Plan :=
  ⟨D,p.n,p.k,p.m,p.mass,p.bits,p.d,p.last,capacity D J r (req p),length D J r (req p)⟩
def cal (D J r : ℕ) (a : Request) : Epoch.Calendar × ℕ :=
  ((a.1,capacity D J r a,length D J r a),a.2.2)
def initialSize (D J r : ℕ) (a : Request) :=
  Robust.maxSize (Sizing.loss D a.1) a.1.2 (length D J r a)
def smaller (D J r : ℕ) (a : Request) : Request :=
  ((Atlas.next a.1.1,a.1.2),(2*Canopy.height D+1)*(initialSize D J r a+length D J r a),a.2.2+1)

def Params : ℕ → Type
  | 0 => Bottom.Param
  | r+1 => Epoch.Params (Params r)
def State : ℕ → Type
  | 0 => Bottom.State
  | r+1 => Roll.State (Params r) (State r)
def impl (D : ℕ) : (r : ℕ) → Impl (Params r) (State r)
  | 0 => Bottom.impl
  | r+1 => Roll.impl D (impl D r)
def params (D J : ℕ) : (r : ℕ) → Request → Params r
  | 0, a => (a.1.1,a.2.2)
  | r+1, a => (cal D J r a,params D J r (smaller D J r a))

def combine (χ A k : ℕ) := A + 3*χ + k*(1+2*χ*(1+A))
def loss (D J : ℕ) : ℕ → Limits → ℕ
  | 0,p => p.m
  | r+1,p =>
    let c := plan D J r p
    combine c.treeLoss c.protectedLoss (loss D J r c.child)
def fees (D J : ℕ) : ℕ → Limits → Fees
  | 0,p => Bottom.fees p
  | r+1,p =>
    let c := plan D J r p
    c.fees (fees D J r c.child)
def inv (D J : ℕ) : (r : ℕ) → Limits → Stage.Inv (State r)
  | 0,p => Bottom.valid p
  | r+1,p =>
    let c := plan D J r p
    Roll.valid c (fees D J r c.child) (params D J r (req c.child)) (inv D J r c.child)

def Ready (D J : ℕ) : ℕ → Limits → Prop
  | 0,p => Cable.room p.bits p.n ∧ p.d=p.last
  | r+1,p => p.ports=Cable.width (Canopy.height D) ∧ (plan D J r p).Sound ∧
      Ready D J r (plan D J r p).child

variable {D J r : ℕ} {p : Limits}

theorem smaller_eq (D J r : ℕ) (p : Limits) :
    smaller D J r (req p)=req (plan D J r p).child := rfl
theorem parent_eq (h : p.ports=Cable.width (Canopy.height D)) (J r : ℕ) :
    (plan D J r p).parent=p := by
  cases p; simp only at h; simp only [plan,Plan.parent,Plan.h,h]

theorem loss_succ (D J r : ℕ) (p : Limits) :
    (loss D J (r+1) p:ℝ)=(plan D J r p).loss (loss D J r (plan D J r p).child) := by
  rw [loss,combine,Plan.loss,Lift.Diagram.loss]; push_cast; rfl

theorem spec (h : Ready D J r p) :
    Spec p (fees D J r p) (loss D J r p) (impl D r) (params D J r (req p)) (inv D J r p) := by
  induction r generalizing p with
  | zero =>
    rw [Ready] at h
    exact Bottom.spec h.1 h.2
  | succ r ih =>
    rw [Ready] at h
    have hh := Roll.spec h.2.1 (ih h.2.2)
    rw [parent_eq h.1] at hh
    rw [loss_succ]; exact hh
end
end WM.Chain
