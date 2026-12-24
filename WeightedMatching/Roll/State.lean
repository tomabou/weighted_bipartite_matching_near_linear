import WeightedMatching.Epoch.Boot
namespace WM.Roll
open Stage Epoch Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Wiring (Log Clean)
open Save (Gains)
noncomputable section
abbrev Meta (A : Type) := Epoch.Params A × ℝ × ℕ
abbrev State (A σ : Type) := Meta A × Epoch.Table σ

variable {A σ : Type}
def valid (c : Plan) (f : Fees) (i : A) (R : Stage.Inv σ) : Stage.Inv (State A σ) :=
  fun E g s x t =>
    ∃ (E₀ : SetE) (B : Base) (b : Delta.Prices) (v : ℕ),
      x.1.1=c.param i ∧ x.1.2.2≤c.j ∧ (E₀ \ E).card ≤ x.1.2.2 ∧
      Guard c B b x.1.2.1 E₀ ∧
      full c f R B b (c.initialSize+x.1.2.2) E g s x.2 v ∧
      t=v+x.1.2.2*c.resetCost f

def combine (v : Meta A) (y : Store (Epoch.Table σ)) : Store (State A σ) := ((v,y.1),y.2)
def next (v : Meta A) : Meta A := (v.1,v.2.1,v.2.2+1)

variable {c : Plan} {E : SetE} {g : Gains} {x : State A σ} {s z : Cable.Scene}
  {v : ℕ} {f : Fees} {i : A} {P : Impl A σ} {R : Stage.Inv σ} {loss : ℝ}

namespace valid
variable (h : valid c f i R E g s x v)
include h
theorem bound : c.allowed E := by
  obtain ⟨_,_,_,_,_,_,_,_,hv,_⟩ := h; exact hv.bound
theorem param : x.1.1=c.param i := by
  obtain ⟨_,_,_,_,h,_⟩ := h; exact h
theorem gains : x.2.2.1.1.2.1=g := by
  obtain ⟨_,_,_,_,_,_,_,_,hv,_⟩ := h; exact hv.gains
theorem above (hs : Spec c.child f loss P i R) (hz : Wiring.Above s z c.d) :
    valid c f i R E g z x v := by
  obtain ⟨a,B,b,t,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨a,B,b,t,h₁,h₂,h₃,h₄,h₅.above hs hz,h₆⟩
theorem registry : ∃ H, Registry.Valid c.n E H x.2.1.2 ∧ x.2.1.2.1.length ≤ c.N+c.cap := by
  obtain ⟨_,_,_,_,_,hj,_,_,⟨a,_,_,_,_,_,_,hr,ht,_⟩,_⟩ := h
  exact ⟨a.H,hr,by unfold Plan.cap; omega⟩
end valid

namespace P
def combine : Code ℝ (fun a : Meta A × Store (Epoch.Table σ) => Roll.combine a.1 a.2) :=
  (arg.fst.pair arg.snd.fst).pair arg.snd.snd
def next : Code ℝ (@Roll.next A) :=
  arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.binary (atom .oneI) .plusI))
end P
end
end WM.Roll
