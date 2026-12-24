import WeightedMatching.Cable.Addresses
namespace WM.Cable.P
open Machine Machine.Code
open Canopy (Stack)
open Priority (Queue Bid)
noncomputable section
abbrev Plan := (ℕ × ℕ) × ℕ × Stack
abbrev Request := Plan × ℝ × Queue × Output
abbrev Combine := Plan × ℝ × Output × Option Bid

def fire : Code ℝ (fun x : ℕ × Bid × ℝ => Cable.fire x.1 x.2.1 x.2.2) :=
  let d := arg.fst.binary (atom .oneI) .plusI
  let v := arg.snd.fst.fst
  let g := arg.snd.fst.seq Oracle.P.sign
  let r := d.pair ((v.seq held).pair ((atom .zero).binary g .minus))
  let z := branch (arg.snd.snd.binary (atom .zero) .le) (atom .nil) (r.binary (atom .nil) .cons)
  (d.pair ((v.seq cur).pair g)).binary z .cons
def choose : Code ℝ (fun x : Plan × Wave × Option Bid =>
    Cable.choose x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  caseOpt arg.snd.snd arg.snd.fst (
    let x := arg.fst.fst
    let a := x.fst.pair x.snd.snd
    let v := ((a.pair arg.snd.fst).seq Node.P.inspect).fst.seq Node.P.cap
    (x.snd.fst.pair (arg.snd.pair v)).seq fire)
def combine : Code ℝ (fun x : Combine =>
    Cable.combine x.1.1.1 x.1.1.2 x.1.2.1 x.2.1 x.1.2.2 x.2.2.1 x.2.2.2) :=
  let d := arg.fst.snd.fst
  let x := arg.snd.snd.fst
  let o := arg.snd.snd.snd
  let a := (d.pair (arg.snd.fst.pair (x.fst.pair o))).seq Oracle.P.answer
  let p := (d.binary (atom .oneI) .plusI).pair ((nat 3).pair (atom .one))
  let k := (arg.fst.pair (x.snd.snd.pair o)).seq choose
  a.pair ((p.binary x.snd.fst .cons).pair k)
def query : Code ℝ (fun x : Request =>
    Cable.query x.1.1.1 x.1.1.2 x.1.2.1 x.2.1 x.1.2.2 x.2.2.1 x.2.2.2) :=
  let x := arg.snd.snd.snd
  let o := (arg.snd.snd.fst.pair x.fst).seq Oracle.P.pick
  (arg.fst.pair (arg.snd.fst.pair (x.pair o))).seq combine

theorem fire_time (d : ℕ) (a : Bid) (r : ℝ) : fire.time (d,a,r) ≤ 245 := by
  have := cur_time a.1; have := held_time a.1; have := Oracle.P.sign_time a
  unfold fire; scalar_time; split <;> omega
variable {C : Atlas.Chart} {s : Oracle.Answer} {o : Option Bid} {t : Queue}
theorem choose_time (d : ℕ) (z : Stack) (l : Wave) (ha : Oracle.Selected C s o) :
    choose.time (((C.n,C.h),d,z),l,o) ≤ 2400*(C.n+C.h+1) := by
  unfold choose; scalar_time; cases o with
  | none => simp only [Option.elim]; omega
  | some a =>
    have := Node.P.inspect_time C.n C.h z a.1 ha.1
    have := Node.P.cap_time (Node.inspect C.n C.h z a.1).1
    have := fire_time d a (Node.cap (Node.inspect C.n C.h z a.1).1)
    simp only [Option.elim]; omega
theorem combine_time (d : ℕ) (z : Stack) (r : ℝ) (x : Output) (ha : Oracle.Selected C x.1 o) :
    combine.time (((C.n,C.h),d,z),r,x,o) ≤ 2700*(C.n+C.h+1) := by
  have := choose_time d z x.2.2 ha
  have := Oracle.P.answer_time d r x.1 o
  unfold combine; scalar_time; rw [nat_time]; omega
theorem query_time (d : ℕ) (z : Stack) (r : ℝ) (x : Output) (ht : Priority.Valid C t)
    (hp : 0<x.1.2.2.1) :
    query.time (((C.n,C.h),d,z),r,t,x) ≤ 2900*(C.n+C.h+1) := by
  have := Oracle.P.pick_time t x.1
  have := combine_time d z r x (Oracle.selected ht hp)
  unfold query; scalar_time; omega
end
end WM.Cable.P
