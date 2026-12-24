import WeightedMatching.Repeat
import WeightedMatching.Scale.Constants

/-! Binary truncation using only comparisons and field operations. The width
halves in each step, and the left endpoint stays a natural multiple of it. -/
namespace WM.Round

variable {W : Type} [Field W] [LinearOrder W]

def half (x : W) (s : W × W) : W × W :=
  let h := s.2 / 2
  (if decide (s.1+h ≤ x) then s.1+h else s.1,h)

def floorGrid (x B : W) (n : ℕ) : W := ((half x)^[n] (0,B)).1

namespace P
open Machine Machine.Code

abbrev Spec (W : Type) := W × W × ℕ

def half : Code W (fun x : W × W × W => Round.half x.1 x.2) :=
  let d : Code W (fun x : W × W × W => x.2.2 / 2) :=
    (arg.snd.snd.binary (constant 2) (.quotient div_zero)).castFun (by intros; simp)
  d.extend ((branch ((arg.fst.snd.fst.binary arg.snd .plus).binary arg.fst.fst .le)
    (arg.fst.snd.fst.binary arg.snd .plus) arg.fst.snd.fst).pair arg.snd)

def floorGrid : Code W (fun x : Spec W => Round.floorGrid x.1 x.2.1 x.2.2) :=
  (times (n := fun x : Spec W => x.2.2) (z := fun x => (0,x.2.1))
    (f := fun x => Round.half x.1.1 x.2)
    arg.snd.snd ((atom .zero).pair arg.snd.fst) ((arg.fst.fst.pair arg.snd).seq half)).fst

theorem half_time (x : W) (s : W × W) : half.time (x,s) ≤ 75 := by
  unfold half
  simp only [time_castFun,constant_time,arg,fst,snd,binary,extend,time_seq,time_pair,time_atom,WM.Machine.Op.steps,time_branch]
  split <;> omega

theorem grid_time (x B : W) (n : ℕ) : floorGrid.time (x,B,n) ≤ 92*n+24 := by
  unfold floorGrid
  rw [fst,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (times_le _ _ _ _ 85 ?_) _) _)
  · scalar_time; omega
  · intro s
    have := half_time x s
    scalar_time
    omega

end P

section
variable {x B : ℝ}

theorem halves (h : 0 ≤ x) (hb : x < B) (n : ℕ) :
    let s := (half x)^[n] (0,B)
    s.2 = B / 2^n ∧ s.1 ≤ x ∧ x < s.1+s.2 ∧ ∃ i : ℕ, s.1 = i*s.2 := by
  induction n with
  | zero => simp [h,hb]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only
    let t := (half x)^[n] (0,B)
    obtain ⟨(hw : t.2 = B / 2^n), (hl : t.1 ≤ x), (hu : x < t.1+t.2), i, (hi : t.1 = i*t.2)⟩ := ih
    have hp : 0 < t.2 := by linarith
    change (half x t).2 = _ ∧ (half x t).1 ≤ x ∧ x < (half x t).1 + (half x t).2 ∧ _
    simp only [half,decide_eq_true_eq]
    refine ⟨by rw [hw,pow_succ,div_div], ?_⟩
    split
    · rename_i ha
      refine ⟨ha,by linarith,2*i+1,?_⟩
      push_cast
      rw [hi]
      ring
    · rename_i ha
      refine ⟨hl,lt_of_not_ge ha,2*i,?_⟩
      push_cast
      rw [hi]
      ring

theorem grid_spec (h : 0 ≤ x) (hb : x < B) (n : ℕ) :
    floorGrid x B n ≤ x ∧ x < floorGrid x B n + B / 2^n ∧
      ∃ i : ℕ, floorGrid x B n = i*(B / 2^n) := by
  obtain ⟨hw,hl,hu,i,hi⟩ := halves h hb n
  rw [hw] at hu hi
  exact ⟨hl,hu,i,hi⟩

end
end WM.Round
