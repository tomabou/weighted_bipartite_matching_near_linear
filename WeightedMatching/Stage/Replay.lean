import WeightedMatching.Stage.Many
namespace WM.Stage
open Machine Machine.Code Finset
open Layer (Arc SetE)
open Cable (Scene)
open Wiring (Log)
open Save (Gains)
noncomputable section
variable {A σ : Type} {p : Limits} {P : Impl A σ} {a : A} {f : Fees} {R : Inv σ} {loss : ℝ}
  {E F : SetE} {g : Gains} {s : Scene} {x : σ} {v : ℕ} {t : Delta.Edits} {r : Flow.Changes}

abbrev Input (σ : Type) := Store σ × Delta.Edits × Flow.Changes
def Impl.replay (P : Impl A σ) : Routine (Input σ) (Store σ) :=
  let d := ((atom .zeroI).pair (arg.fst.pair arg.snd.fst.fst)).seq P.remove.many.code
  let e := ((atom .zeroI).pair (d.pair arg.snd.fst.snd)).seq P.add.many.code
  let h := ((atom .zeroI).pair (e.pair arg.snd.snd)).seq P.raise.many.code
  ⟨fun b =>
    let y := P.remove.many.fn (0,b.1,b.2.1.1)
    let z := P.add.many.fn (0,y,b.2.1.2)
    P.raise.many.fn (0,z,b.2.2),h⟩
def Fees.edge (f : Fees) := f.edit+20
def Fees.change (f : Fees) := f.gain+20
def Fees.pay (f : Fees) (t : Delta.Edits) (r : Flow.Changes) :=
  f.edge*Delta.cost t+f.change*r.length+100

theorem Spec.replay (h : Spec p f loss P a R) (hx : R E g s x v)
    (ht : Delta.Valid E F t) (hb : p.allowed F) (hr : Flow.legal p.n r) (l : Log) :
    Done p (R F (Flow.applyAll p.n g r)) s l (P.replay.fn ((x,l),t,r))
      (P.replay.code.time ((x,l),t,r)) (v+f.pay t r) := by
  have hd := h.removeAll hx ht.old ht.left l
  have hc : p.allowed (E \ t.1.toFinset ∪ t.2.toFinset) := ht.final.symm ▸ hb
  have hh := hd.thenDo (c:=f.edge*t.2.length+12) (fun s v hy => by
    rw [← Nat.add_assoc]; exact h.addAll hy ht.new ht.disjoint hc _)
  rw [ht.final] at hh
  have hg := hh.thenDo (c:=f.change*r.length+12) (fun s v hy => by
    rw [← Nat.add_assoc]; exact h.raiseAll hy hr _)
  apply hg.weaken
  simp only [Impl.replay,Prod.mk.eta,Fees.pay,Fees.edge,Fees.change,Delta.cost,Nat.mul_add]
  scalar_time; omega

end
end WM.Stage
