import WeightedMatching.Epoch.Attach
namespace WM.Epoch
open Stage Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Track (Scene)
open Wiring (Log)
open Save (Gains)
noncomputable section

abbrev Table (σ : Type) := (Fixed × Registry.Book) × Core σ
variable {A σ : Type}
def full (c : Plan) (f : Fees) (R : Stage.Inv σ) (B : Base) (b : Delta.Prices) (u : ℕ) :
    Stage.Inv (Table σ) := fun E g s x t =>
  ∃ (a : Scene) (F : SetE) (m : Trie.Mask),
    E=a.H ∪ F ∧ g=a.g ∧ x.1.1=c.fixed b m ∧ Knows c B m ∧
    Registry.Valid c.n E a.H x.1.2 ∧ x.1.2.1.length≤c.N+u ∧
    Space a F u ∧ Active c f R B b a F s x.2 t

def cover (w : Fixed) (r : Registry.Book) (x : Store (Core σ)) : Store (Table σ) :=
  (((w,r),x.1),x.2)
abbrev Edit (σ : Type) := Store (Table σ) × Arc
def trial {T : Type} (a : Store (Table σ) × T) : Action σ T :=
  ((a.1.1.1.1,a.1.1.2,a.1.2),a.2)
def add (D : ℕ) (P : Impl A σ) (a : Edit σ) :=
  let w := a.1.1.1.1
  cover w (Registry.add w.1.1.1 a.1.1.1.2 a.2 false) (attach D P (trial a))
def remove (D : ℕ) (P : Impl A σ) (a : Edit σ) :=
  let w := a.1.1.1.1
  let v := a.1.1.1.2
  let y := if Registry.ordinary w.1.1.1 v a.2 then erase D P (trial a) else drop P (trial a)
  cover w (Registry.remove w.1.1.1 v a.2) y
def change (D : ℕ) (P : Impl A σ) (a : Store (Table σ) × Change) :=
  cover a.1.1.1.1 a.1.1.1.2 (raise D P (trial a))

namespace P
def cover : Code ℝ (fun a : (Fixed × Registry.Book) × Store (Core σ) =>
    Epoch.cover a.1.1 a.1.2 a.2) :=
  (arg.fst.pair arg.snd.fst).pair arg.snd.snd
def trial {T : Type} : Code ℝ (@Epoch.trial σ T) :=
  (arg.fst.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.fst.snd)).pair arg.snd
def add (D : ℕ) (P : Impl A σ) : Code ℝ (Epoch.add D P) :=
  let z := arg.fst.fst.fst
  let v := z.fst
  let r := (v.fst.fst.fst.pair (z.snd.pair (arg.snd.pair (atom (.flag false))))).seq Registry.P.add
  ((v.pair r).pair (trial.seq (attach D P))).seq cover
def remove (D : ℕ) (P : Impl A σ) : Code ℝ (Epoch.remove D P) :=
  let z := arg.fst.fst.fst
  let v := z.fst
  let u := v.fst.fst.fst.pair (z.snd.pair arg.snd)
  let r := u.seq Registry.P.remove
  let x := branch (u.seq Registry.P.ordinary) (trial.seq (erase D P)) (trial.seq (drop P))
  ((v.pair r).pair x).seq cover
def change (D : ℕ) (P : Impl A σ) : Code ℝ (Epoch.change D P) :=
  (arg.fst.fst.fst.pair (trial.seq (raise D P))).seq cover
variable (D : ℕ) (P : Impl A σ) (w : Fixed) (v : Registry.Book) (x : Core σ) (l : Log)
theorem add_time (e : Arc) :
    (add D P).time (((((w,v),x),l)),e) ≤
      (attach D P).time ((w,x,l),e)+500*(w.1.1.1+1) := by
  have := Registry.P.add_time w.1.1.1 v e false
  unfold add cover trial; scalar_time; simp only [Epoch.trial]; omega
theorem remove_time (e : Arc) :
    (remove D P).time ((((w,v),x),l),e) ≤
      (if Registry.ordinary w.1.1.1 v e then (erase D P).time ((w,x,l),e)
        else (drop P).time ((w,x,l),e))+650*(w.1.1.1+1) := by
  have := Registry.P.remove_time w.1.1.1 v e
  have := Registry.P.ordinary_time w.1.1.1 v e
  unfold remove cover trial; scalar_time; simp only [Epoch.trial]; split <;> omega
theorem change_time (j : Change) :
    (change D P).time ((((w,v),x),l),j) ≤ (raise D P).time ((w,x,l),j)+100 := by
  unfold change cover trial; scalar_time; simp only [Epoch.trial]; omega
end P

def adding (D : ℕ) (P : Impl A σ) : Routine (Edit σ) (Store (Table σ)) := ⟨_,Epoch.P.add D P⟩
end
end WM.Epoch
