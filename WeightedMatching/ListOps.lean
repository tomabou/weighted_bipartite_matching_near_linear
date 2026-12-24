import WeightedMatching.Repeat
import WeightedMatching.ScanInv

namespace WM.Machine.Code
variable {A W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def replicate : Code W (fun x : ℕ × A => List.replicate x.1 x.2) :=
  (times arg.fst (atom .nil)
    (arg.fst.snd.binary arg.snd .cons)).castFun (by
      rintro ⟨n,a⟩
      induction n with
      | zero => rfl
      | succ n ih => dsimp only at *; rw [Function.iterate_succ_apply',ih,List.replicate_succ])

theorem replicate_time (n : ℕ) (a : A) : replicate.time (W := W) (n,a) ≤ 18*n+13 := by
  rw [replicate,time_castFun]
  apply le_trans (times_le _ _ _ _ 11 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

def splitStep (x : ℕ × List A × List A) (a : A) :=
  if decide (x.1 = 0) then (0,x.2.1,a::x.2.2) else (x.1-1,a::x.2.1,x.2.2)

theorem splitStep_eq (l : List A) (n : ℕ) (a b : List A) :
    l.foldl splitStep (n,a,b) =
      (n-l.length,(l.take n).reverse ++ a,(l.drop n).reverse ++ b) := by
  induction l generalizing n a b with
  | nil => simp
  | cons v l ih =>
    cases n with
    | zero => simp [splitStep,ih]
    | succ n =>
      rw [List.foldl_cons,show splitStep (n+1,a,b) v = (n,v::a,b) by simp [splitStep],ih]
      simp

def splitAt : Code W (fun x : ℕ × List A => (x.2.take x.1,x.2.drop x.1)) :=
  (scan arg.snd (arg.fst.pair ((atom .nil).pair (atom .nil)))
    (f := fun x => splitStep x.2.1 x.2.2)
    (branch (arg.snd.fst.fst.binary (atom .zeroI) .eqI)
      ((atom .zeroI).pair (arg.snd.fst.snd.fst.pair (arg.snd.snd.binary arg.snd.fst.snd.snd .cons)))
      ((arg.snd.fst.fst.binary (atom .oneI) .minusI).pair
        ((arg.snd.snd.binary arg.snd.fst.snd.fst .cons).pair arg.snd.fst.snd.snd)))).seq
      (arg.snd.fst.rev.pair arg.snd.snd.rev) |>.castFun (by
        intro x; simp [splitStep_eq])

theorem splitAt_time (n : ℕ) (l : List A) : splitAt.time (W := W) (n,l) ≤ 100*l.length+32 := by
  rw [splitAt,time_castFun,time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (scan_le _ _ _ _ 57 ?_)
    (Nat.add_le_add_right (Nat.add_le_add (rev_le _ _) (rev_le _ _)) _)) _)
  · simp only [splitStep_eq,List.append_nil,List.length_reverse,List.length_take,List.length_drop]
    scalar_time; omega
  · intros; scalar_time; split <;> omega

end WM.Machine.Code
