import WeightedMatching.Route.BreakCode
import WeightedMatching.LoopPay

/-! Pay for updating the flow when advancing the stack.
This removes one factor of H in the search cost. -/
namespace WM.Route.P
open Machine Machine.Code Trie
noncomputable section

def credit (x : Settings) (s : State) := (382*bits x+267)*(Route.stack s).length

theorem examine_credit (x : Settings) (s : State) (i : ℕ) :
    credit x (Route.examine x s i) ≤ credit x s+(382*bits x+267) := by
  rw [credit,credit,← Nat.mul_succ]
  apply Nat.mul_le_mul_left
  unfold Route.examine
  cases (left x (Route.rows s) i).head? with
  | none =>
    simp only [Option.elim_none,Route.climb,Route.stack,List.length_tail]
    omega
  | some d =>
    simp only [Option.elim_some]
    split
    · exact le_rfl
    · exact Nat.le_succ _

theorem proceed_credit (x : Settings) (s : State) (a : Token) (i : ℕ) :
    proceed.time (((x,s),a),i) +
      credit x ((Route.slots x (Route.room s) i).head?.elim (Route.examine x s i)
        (Route.success x s a i)) ≤ 2300*bits x+1700+credit x s := by
  have := slots_time x (Route.room s) i
  have := examine_time x s i
  have := examine_credit x s i
  unfold proceed room; scalar_time
  unfold Route.room at *
  cases (Route.slots x s.1.2.2 i).head? with
  | none => simp only [Option.elim_none]; omega
  | some j =>
    have := success_time x s a i j
    simp only [Option.elim_some,credit,Route.success,Route.stack,List.length_nil,mul_zero] at *
    omega

theorem go_credit (x : Settings) (s : State) (a : Token) :
    go.time ((x,s),a) + credit x (Route.go x s a) ≤ 2610*bits x+2000+credit x s := by
  have := proceed_credit x s a (Route.active a.1 (Route.stack s))
  have := guard_time x s a
  have := fail_time ((x,s),a)
  have := where_time x s a
  have hf : credit x (Route.fail s a) = 0 := by simp [credit,Route.stack,Route.fail]
  unfold go; scalar_time
  simp only [Route.go]
  split <;> omega

theorem step_credit (x : Settings) (s : State) :
    step.time (x,s) + (Route.step x s).elim (credit x) (fun _ => 0) ≤
      2700*(bits x+1)+credit x s := by
  unfold step; scalar_time
  simp only [Route.step]
  cases (Route.todo s).head? with
  | none => simp only [Option.elim_none,Sum.elim]; omega
  | some a =>
    have := go_credit x s a
    simp only [Option.elim_some,Sum.elim]; omega

theorem linear_time (x : Settings) (B : ℕ) (l : Source) (t : Slots) :
    solve.time (x,B,l,t) ≤ 31000*(bits x+1)*(height x+1)*(B+l.length+1) := by
  have hf := fuel_time (x,B,l,t)
  have hi := init_time (x,B,l,t)
  have hz : credit x (Route.init l t) = 0 := by simp [credit,Route.stack,Route.init]
  rw [solve,time_caseSum]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (loop_pay fuel init ((arg.fst.fst.pair arg.snd).seq step) (x,B,l,t) (fun _ => True)
      (2700*(bits x+1)+10) (credit x) trivial ?_) _) _)
  · scalar_time
    dsimp only at hf ⊢
    rw [hz]
    have hm := Nat.mul_le_mul_left (6+(2700*(bits x+1)+10)) (fuel_le (height x) B l.length)
    generalize iterate _ _ _ = y
    cases y <;> simp only [Sum.elim] <;> ring_nf at * <;> omega
  · intro s _
    refine ⟨?_,fun _ _ => trivial⟩
    have := step_credit x s
    scalar_time; omega

end
end WM.Route.P
