import WeightedMatching.Game.Attach

namespace WM.Route.Game
def climb (n : ℕ) (p : ℕ × ℕ) :=
  if decide (p.2+p.2 ≤ n) then (p.1+1,p.2+p.2) else p
def peak (n : ℕ) := (climb n)^[n] (0,1)

theorem peak_eq {n : ℕ} (hn : 0 < n) : peak n = (n.log2,2^n.log2) := by
  have hh : ∀ j, (climb n)^[j] (0,1) = (min j n.log2,2^min j n.log2) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [Function.iterate_succ_apply',ih,climb,decide_eq_true_eq,← two_mul,← pow_succ',
        ← Nat.le_log2 hn.ne']
      split
      · next h => simp only [show min j n.log2+1 = min (j+1) n.log2 by omega]
      · next h => rw [show min j n.log2 = min (j+1) n.log2 by omega]
  have hl : n.log2 < n := (Nat.log2_lt hn.ne').mpr (Nat.lt_two_pow_self)
  rw [peak,hh,min_eq_right hl.le]

namespace P
open Machine Machine.Code
noncomputable section

def climb : Code ℝ (fun x : ℕ × ℕ × ℕ => Game.climb x.1 x.2) :=
  let v := arg.snd.snd.binary arg.snd.snd .plusI
  branch (v.binary arg.fst .leI)
    ((arg.snd.fst.binary (atom .oneI) .plusI).pair v) arg.snd

def peak : Code ℝ Game.peak :=
  times arg ((atom .zeroI).pair (atom .oneI)) climb

def width : Code ℝ (fun n : ℕ => 2^n) :=
  (times arg (atom .oneI) (arg.snd.binary (nat 2) .mulI)).castFun (by
    intro n
    change (fun k => k*2)^[n] 1 = 2^n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ])

def lastPair : Code ℝ (fun y : ℕ × List ℕ => Game.lastPair y.2 y.1) :=
  splitAt.extend
    (arg.snd.snd.pair ((((arg.fst.snd.len.binary arg.fst.fst .minusI).pair arg.snd.fst).seq splitAt).fst))

theorem peak_time (n : ℕ) : peak.time n ≤ 57*n+13 := by
  apply le_trans (times_le _ _ _ _ 50 ?_)
  · scalar_time; omega
  · intros; unfold climb; scalar_time; split <;> omega

theorem width_time (n : ℕ) : width.time n ≤ 22*n+11 := by
  rw [width,time_castFun]
  apply le_trans (times_le _ _ _ _ 15 ?_)
  · scalar_time; omega
  · intros; simp only [arg,binary,snd,nat_time,time_atom,WM.Machine.Op.steps,time_seq,time_pair]; decide

theorem lastPair_time (n : ℕ) (l : List ℕ) : lastPair.time (n,l) ≤ 215*l.length+110 := by
  have := splitAt_time (W := ℝ) n l
  have hh := splitAt_time (W := ℝ) (l.length-n) (l.take n)
  rw [List.length_take] at hh
  have ht := len_le (W := ℝ) arg.fst.snd ((n,l),l.take n,l.drop n)
  unfold lastPair
  simp only [extend,arg,binary,snd,fst,time_atom,WM.Machine.Op.steps,time_seq,time_pair] at ht ⊢
  omega

end
end P
end WM.Route.Game
