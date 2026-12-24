import WeightedMatching.Repeat
import WeightedMatching.Append
import Mathlib.Data.Real.Basic

namespace WM.Machine.Code
variable {Γ A B W : Type} [Field W] [LinearOrder W]

def minW : Code W (fun x : W × W => min x.1 x.2) :=
  (branch (arg.fst.binary arg.snd .le) arg.fst arg.snd).castFun (by
    intro x; simp only [decide_eq_true_eq]; split <;> simp_all [min_def])

theorem minW_time (x : W × W) : minW.time x = 13 := by
  unfold minW
  rw [time_castFun]
  scalar_time
  split <;> rfl

def absW [IsStrictOrderedRing W] : Code W (fun x : W => |x|) :=
  (branch ((atom .zero).binary arg .le) arg ((atom .zero).binary arg .minus)).castFun (by
    intro x; simp only [decide_eq_true_eq]; split
    · next h => rw [abs_of_nonneg h]
    · next h => rw [abs_of_neg (lt_of_not_ge h),zero_sub])

theorem absW_time [IsStrictOrderedRing W] (x : W) : absW.time x ≤ 11 := by
  unfold absW
  rw [time_castFun]; scalar_time; split <;> omega

def power : Code W (fun x : W × ℕ => x.1^x.2) :=
  (times (A := W) arg.snd (atom .one)
    (arg.snd.binary arg.fst.fst .times)).castFun (by
      rintro ⟨a,n⟩
      induction n with
      | zero => exact (pow_zero a).symm
      | succ n ih =>
        dsimp only at *
        rw [Function.iterate_succ_apply',ih,pow_succ])

theorem power_time (x : W) (n : ℕ) : power.time (x,n) ≤ 18*n+13 := by
  rw [power,time_castFun]
  apply le_trans (times_le _ _ _ _ 11 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

def two {Γ : Type} : Code W (fun _ : Γ => (2:W)) :=
  (constant 2).castFun (by intro; simp)

theorem two_time (x : Γ) : (two (W := W)).time x = 9 := by
  rw [two,time_castFun,constant_time]

def powTwo : Code W (fun n : ℕ => (2:W)^n) := (two.pair arg).seq power

theorem powTwo_time (n : ℕ) : (powTwo (W := W)).time n ≤ 18*n+25 := by
  have := power_time (2:W) n
  rw [powTwo,time_seq,time_pair,two_time,arg,time_atom]; simp only [WM.Machine.Op.steps]
  omega

def toWeight : Code W (fun n : ℕ => (n:W)) :=
  (times (A := W) arg (atom .zero) (arg.snd.binary (atom .one) .plus)).castFun (by
    intro n
    induction n with
    | zero => exact Nat.cast_zero.symm
    | succ n ih =>
      dsimp only at *
      rw [Function.iterate_succ_apply',ih,Nat.cast_succ])

theorem toWeight_time (n : ℕ) : (toWeight (W := W)).time n ≤ 14*n+11 := by
  rw [toWeight,time_castFun]
  apply le_trans (times_le _ _ _ _ 7 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

variable {l : Γ → List A} {f : Γ × A → List B}

def flatMap (p : Code W l) (q : Code W f) :
    Code W (fun x => (l x).flatMap fun a => f (x,a)) :=
  (backward p (atom .nil)
    (((arg.fst.pair arg.snd.snd).seq q).append arg.snd.fst)).castFun (by
      intro x
      induction l x with
      | nil => rfl
      | cons a as' ih => simp only [List.foldr_cons,List.flatMap_cons,ih])

theorem flatMap_le (p : Code W l) (q : Code W f) (x : Γ) (c k : ℕ)
    (h : ∀ a ∈ l x, q.time (x,a) ≤ c ∧ (f (x,a)).length ≤ k) :
    (p.flatMap q).time x ≤ p.time x + (50+c+38*k)*(l x).length + 6 := by
  rw [flatMap,time_castFun]
  apply le_trans (backward_le _ _ _ _ (25+c+38*k) ?_)
  · rw [time_atom,show 25+(25+c+38*k) = 50+c+38*k by omega]; simp only [WM.Machine.Op.steps]; omega
  · intro a ha b
    obtain ⟨ht,hl⟩ := h a ha
    apply le_trans (append_le _ _ _)
    scalar_time; omega

end WM.Machine.Code
