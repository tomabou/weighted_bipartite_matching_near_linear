import WeightedMatching.Cable.Bottom
namespace WM.Cable.P
open Machine Machine.Code
noncomputable section
def out : Code ℝ Cable.out := ((nat 4).binary arg .mulI).binary (atom .oneI) .plusI
def cur : Code ℝ Cable.cur := ((nat 4).binary arg .mulI).binary (nat 2) .plusI
def held : Code ℝ Cable.held := ((nat 2).binary arg .mulI).seq out
def idle {A : Type} : Code ℝ (fun _ : A => Cable.idle) := (atom .zeroI).pair (atom .one)
def pin : Code ℝ (fun a : ℕ × ℝ => Cable.pin a.1 a.2) :=
  let p := (atom .zero).binary arg.snd .le
  let q := arg.snd.binary (atom .zero) .le
  branch (p.binary q .andB) idle arg
def two : Code ℝ (fun a : ℕ × ℕ => Cable.pair a.1 a.2) :=
  let x := arg.fst.pair (atom .one)
  let y := arg.snd.pair ((atom .zero).binary (atom .one) .minus)
  branch (arg.fst.binary arg.snd .eqI)
    (idle.binary (idle.binary (atom .nil) .cons) .cons)
    (x.binary (y.binary (atom .nil) .cons) .cons)
def copies : Code ℝ Cable.copies :=
  let j := ((nat 2).binary arg .mulI).binary (atom .oneI) .plusI
  ((j.seq out).pair (atom .one)).binary (atom .nil) .cons
theorem out_time (i : ℕ) : out.time i ≤ 27 := by unfold out; scalar_time; rw [nat_time]; omega
theorem cur_time (i : ℕ) : cur.time i ≤ 36 := by unfold cur; scalar_time; rw [nat_time,nat_time]; omega
theorem held_time (i : ℕ) : held.time i ≤ 44 := by
  have := out_time (2*i); unfold held; scalar_time; rw [nat_time]; omega
theorem pin_time (i : ℕ) (a : ℝ) : pin.time (i,a) ≤ 32 := by
  unfold pin idle; scalar_time; split <;> omega
theorem two_time (i j : ℕ) : two.time (i,j) ≤ 44 := by
  unfold two idle; scalar_time; split <;> omega
theorem copies_time (i : ℕ) : copies.time i ≤ 60 := by
  have := out_time (2*i+1); unfold copies; scalar_time; rw [nat_time]; omega
end
end WM.Cable.P
