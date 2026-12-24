import WeightedMatching.Epoch.Active
namespace WM.Epoch
open Stage Machine Machine.Code
open Layer (Base SetE Arc)
open Canopy (height Ladder Device)
open Track (Scene)
open Flow (Changes)
open Wiring (Log)
noncomputable section

abbrev Local := Device × Priority.Queue
abbrev Memo := Local × Log × Delta.Edits × Changes
abbrev Task := (Data × Local) × Device × Changes

def pack (D : ℕ) (a : Task) (l : Notify.Log) : Memo :=
  let n := a.1.1.1.1
  let d := a.1.1.1.2
  let p := a.1.1.2
  let x := a.1.2.1.2.2
  let y := a.2.1
  let z := y.2.2
  let t := Priority.refresh n (height D) z a.1.2.2 l.2.1
  let u := Wiring.refresh d ((n,height D),z,p) y.1.1.2.1 l.1
  let e := Delta.send n (height D) x z l.2.2 p Delta.empty
  let r := a.2.2++Flow.changes n (height D) x z l.2.1
  ((y,t),u,e,r)
def memo (D : ℕ) (a : Task) := pack D a (Notify.gather D a.1.1.1.1 a.2.1)
def input {σ : Type} (x : Store σ) (m : Memo) : Stage.Input σ := ((x.1,m.2.1++x.2),m.2.2)
def merge {σ : Type} (a : Local) (x : Store σ) : Store (Core σ) := ((a,x.1),x.2)
def relay {A σ : Type} (P : Impl A σ) (x : Store σ) (m : Memo) :=
  merge m.1 (P.replay.fn (input x m))
abbrev Work (σ : Type) := (Data × Store (Core σ)) × Device × Changes
def work {A σ : Type} (D : ℕ) (P : Impl A σ) (a : Work σ) :=
  relay P (a.1.2.1.2,a.1.2.2) (memo D ((a.1.1,a.1.2.1.1),a.2))

namespace P
def increments (D : ℕ) : Code ℝ (fun a : Task × Notify.Log => (pack D a.1 a.2).2.2.2) :=
  let b := arg.fst.fst
  let x := b.snd.fst.snd.snd
  let z := arg.fst.snd.fst.snd.snd
  let r := (b.fst.fst.fst.pair (nat (height D))).pair (x.pair z)
  arg.fst.snd.snd.append ((r.pair arg.snd.snd.fst).seq Flow.P.changes)
def pack (D : ℕ) : Code ℝ (fun a : Task × Notify.Log => Epoch.pack D a.1 a.2) :=
  let b := arg.fst.fst
  let u := b.fst.fst
  let x := b.snd.fst.snd.snd
  let y := arg.fst.snd.fst
  let z := y.snd.snd
  let nh := u.fst.pair (nat (height D))
  let t := ((nh.pair z).pair (b.snd.snd.pair arg.snd.snd.fst)).seq Priority.P.refresh
  let addr := nh.pair (z.pair b.fst.snd)
  let l := (u.snd.pair (addr.pair (y.fst.fst.snd.fst.pair arg.snd.fst))).seq Wiring.P.refresh
  let q := nh.pair (x.pair z)
  let r := arg.snd.snd.snd.pair (b.fst.snd.pair ((atom .nil).pair (atom .nil)))
  let e := (q.pair r).seq Delta.P.send
  (y.pair t).pair (l.pair (e.pair (increments D)))
def memo (D : ℕ) : Code ℝ (Epoch.memo D) :=
  ((arg.fst.fst.fst.fst.pair arg.snd.fst).seq (Notify.P.gather D)).extend (pack D)
variable {A σ : Type}
def input : Code ℝ (fun a : Store σ × Memo => Epoch.input a.1 a.2) :=
  (arg.fst.fst.pair (arg.snd.snd.fst.append arg.fst.snd)).pair arg.snd.snd.snd
def relay (P : Impl A σ) : Code ℝ (fun a : Store σ × Memo => Epoch.relay P a.1 a.2) :=
  (input.seq P.replay.code).extend ((arg.fst.snd.fst.pair arg.snd.fst).pair arg.snd.snd)
def work (D : ℕ) (P : Impl A σ) : Code ℝ (Epoch.work D P) :=
  let x := arg.fst.snd
  let v := ((arg.fst.fst.pair x.fst.fst).pair arg.snd).seq (memo D)
  ((x.fst.snd.pair x.snd).pair v).seq (relay P)

theorem input_time (x : Store σ) (m : Memo) : input.time (x,m) ≤ 38*m.2.1.length+60 := by
  have hh := (arg (W:=ℝ) (Γ:=Store σ × Memo)).snd.snd.fst.append_le arg.fst.snd (x,m)
  simp only [input,arg,fst,snd,time_pair,time_seq,time_atom,WM.Machine.Op.steps] at *; omega
theorem relay_time (P : Impl A σ) (x : Store σ) (m : Memo) :
    (relay P).time (x,m) ≤ P.replay.code.time (Epoch.input x m)+38*m.2.1.length+110 := by
  have := input_time x m; unfold relay; scalar_time; omega
theorem work_time (D : ℕ) (P : Impl A σ) (a : Data) (x : Core σ) (l : Log) (y : Device) (r : Changes) :
    let b : Task := ((a,x.1),y,r)
    let m := Epoch.memo D b
    (work D P).time ((a,x,l),y,r) ≤
      (memo D).time b+P.replay.code.time (Epoch.input (x.2,l) m)+38*m.2.1.length+180 := by
  have := relay_time P (x.2,l) (Epoch.memo D ((a,x.1),y,r))
  unfold work; scalar_time; omega
end P
end
end WM.Epoch
