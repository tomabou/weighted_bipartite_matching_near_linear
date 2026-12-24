import WeightedMatching.Repeat
import WeightedMatching.Insertion

/-! Stable merging with two read cursors. A comparison is itself
a program, and its time is included for each pair of heads. -/
namespace WM.Sorting
open Machine Machine.Code
variable {A W : Type} (s : A → A → Bool)
abbrev Cursor (A : Type) := List A × List A × List A

def move (x : Cursor A) : Cursor A :=
  x.2.1.head?.elim
    (x.2.2.head?.elim x (fun b => (b::x.1,[],x.2.2.tail)))
    (fun a =>
      let l := (a::x.1,x.2.1.tail,x.2.2)
      x.2.2.head?.elim l (fun b => if s a b then l else (b::x.1,x.2.1,x.2.2.tail)))

theorem move_eq (a b c : List A) :
    ((move s)^[a.length+b.length] (c,a,b)).1.reverse = c.reverse ++ a.merge b s := by
  generalize hn : a.length+b.length = n
  induction n generalizing a b c with
  | zero =>
    have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
    have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst a b
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases a <;> cases b <;> simp only [List.length_nil,List.length_cons] at hn
    · omega
    · rename_i b bs
      change ((move s)^[n] (b::c,[],bs)).1.reverse = _
      rw [ih _ _ _ (by simp; omega)]
      simp
    · rename_i a as'
      change ((move s)^[n] (a::c,as',[])).1.reverse = _
      rw [ih _ _ _ (by simp; omega)]
      simp
    · rename_i a as' b bs
      cases hs : s a b
      · rw [show move s (c,a::as',b::bs) = (b::c,a::as',bs) by simp [move,hs],ih _ _ _ (by simp; omega)]
        simp [hs]
      · rw [show move s (c,a::as',b::bs) = (a::c,as',b::bs) by simp [move,hs],ih _ _ _ (by simp; omega)]
        simp [hs]

variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {s} (cmp : Code W (fun x : A × A => s x.1 x.2))

def left : Code W (fun x : Cursor A × A => (x.2::x.1.1,x.1.2.1.tail,x.1.2.2)) :=
  (arg.snd.binary arg.fst.fst .cons).pair
    ((arg.fst.snd.fst.unary .tail).pair arg.fst.snd.snd)

def moveCode : Code W (move s) :=
  caseOpt (arg.snd.fst.unary .head?)
    (caseOpt (arg.snd.snd.unary .head?) arg
      ((arg.snd.binary arg.fst.fst .cons).pair
        ((atom .nil).pair (arg.fst.snd.snd.unary .tail))))
    (caseOpt (arg.fst.snd.snd.unary .head?) left
      (branch ((arg.fst.snd.pair arg.snd).seq cmp) (arg.fst.seq left)
        ((arg.snd.binary arg.fst.fst.fst .cons).pair
          (arg.fst.fst.snd.fst.pair (arg.fst.fst.snd.snd.unary .tail)))))

def merge : Code W (fun x : List A × List A => x.1.merge x.2 s) :=
  (times (arg.fst.len.binary arg.snd.len .plusI) ((atom .nil).pair arg)
    (arg.snd.seq (moveCode cmp))).fst.rev.castFun (fun x => by
      simpa using move_eq s x.1 x.2 [])

variable {k : ℕ}

theorem move_le (h : ∀ x, cmp.time x ≤ k) (x : Cursor A) :
    (moveCode cmp).time x ≤ 85+k := by
  unfold moveCode left
  scalar_time
  cases x.2.1.head? <;> cases x.2.2.head? <;>
    simp only [Option.elim_some,Option.elim_none]
  all_goals try omega
  rename_i a b
  have := h (a,b)
  split <;> omega

theorem merge_le (h : ∀ x, cmp.time x ≤ k) (x : List A × List A) :
    (merge cmp).time x ≤ (140+k)*(x.1.length+x.2.length)+35 := by
  have hm := move_eq s x.1 x.2 []
  have he := congrArg List.length hm
  simp only [List.nil_append,List.reverse_nil,List.length_reverse,List.length_merge] at he
  unfold merge
  rw [time_castFun]
  apply (rev_le _ _).trans
  rw [he,fst,time_seq]
  have hl := len_le (W := W) arg.fst x
  have hr := len_le (W := W) arg.snd x
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (times_le _ _ _ _ (89+k) (by
      intro a; have := move_le cmp h a; scalar_time; omega)) _) _) _) _)
  simp only [arg, fst,snd,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps,Nat.add_mul,Nat.mul_add] at *
  omega

end WM.Sorting
