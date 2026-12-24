import WeightedMatching.Repeat
import Mathlib.Data.Nat.Sqrt

/-! Linear-time construction of the vertex index list and the integral
square root. These routines are used only after the sparse input gate. -/
namespace WM.Machine.Code
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def down (s : ℕ × List ℕ) := (s.1-1,(s.1-1)::s.2)

theorem down_spec (n : ℕ) (a : List ℕ) :
    down^[n] (n,a) = (0,List.range n ++ a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change down^[n] (n,n::a) = _
    rw [ih,List.range_succ,List.append_assoc]
    rfl

def range : Code W List.range :=
  (times (n := fun n : ℕ => n) (z := fun n => (n,[]))
    (f := fun x => down x.2) arg (arg.pair (atom .nil))
    ((arg.snd.fst.binary (atom .oneI) .minusI).pair
      ((arg.snd.fst.binary (atom .oneI) .minusI).binary arg.snd.snd .cons))).snd.castFun
    (by intro x; change (down^[x] (x,[])).2 = _; rw [down_spec,List.append_nil])

theorem range_time (n : ℕ) : (range (W := W)).time n ≤ 35*n+15 := by
  rw [range,time_castFun,snd,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (times_le _ _ _ _ 28 ?_) _) _)
  · scalar_time; omega
  · intros; scalar_time; omega

def raiseRoot (n k : ℕ) := if decide ((k+1)*(k+1) ≤ n) then k+1 else k

theorem raise_spec (n i : ℕ) : (raiseRoot n)^[i] 0 = min i n.sqrt := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [raiseRoot,decide_eq_true_eq,← Nat.le_sqrt]
    split <;> omega

def sqrt : Code W Nat.sqrt :=
  let incr : Code W (fun x : ℕ × ℕ => x.2+1) := arg.snd.binary (atom .oneI) .plusI
  (times (n := fun n : ℕ => n) (z := fun _ => 0)
    (f := fun x => raiseRoot x.1 x.2) arg (atom .zeroI)
    (branch ((incr.binary incr .mulI).binary arg.fst .leI) incr arg.snd)).castFun
    (by intro n; change (raiseRoot n)^[n] 0 = _; rw [raise_spec,min_eq_right (Nat.sqrt_le_self n)])

theorem sqrt_time (n : ℕ) : (sqrt (W := W)).time n ≤ 38*n+11 := by
  unfold sqrt
  rw [time_castFun]
  apply le_trans (times_le _ _ _ _ 31 ?_)
  · scalar_time; omega
  · intros; scalar_time; split <;> omega

end WM.Machine.Code
