import WeightedMatching.Oracle.Lift
namespace WM.Oracle
open Machine Machine.Code
open Priority (Queue Bid)
noncomputable section
namespace P

def sign : Code ℝ Oracle.sign :=
  branch ((atom .zero).binary arg.snd.fst .le) (atom .one) ((atom .zero).binary (atom .one) .minus)
def prefer : Code ℝ (fun a : Answer × Bid => Oracle.prefer a.1 a.2) :=
  (arg.fst.snd.fst.binary arg.snd.snd.snd .times).binary
    ((arg.snd.snd.fst.seq absW).binary arg.fst.snd.snd.fst .times) .le
def pick : Code ℝ (fun a : Queue × Answer => Oracle.pick a.1 a.2) :=
  caseOpt (arg.fst.seq Trie.P.summary) (atom .none)
    (branch ((arg.fst.snd.pair arg.snd).seq prefer) (arg.snd.unary .some) (atom .none))
abbrev Args := ℕ × ℝ × Answer × Option Bid
def answer : Code ℝ (fun a : Args => Oracle.answer a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let c := arg.snd.fst.binary arg.snd.snd.fst.fst .plus
  let v := (arg.snd.snd.fst.seq absW).pair (arg.snd.snd.snd.pair
    ((arg.fst.fst.pair arg.snd).unary .some))
  c.pair (caseOpt arg.snd.snd.snd arg.snd.snd.fst.snd v)

theorem sign_time (a : Bid) : sign.time a ≤ 18 := by unfold sign; scalar_time; split <;> omega
theorem prefer_time (s : Answer) (a : Bid) : prefer.time (s,a) ≤ 65 := by
  have := absW_time a.2.1; unfold prefer; scalar_time; omega
theorem pick_time (t : Queue) (s : Answer) : pick.time (t,s) ≤ 110 := by
  have := Trie.P.summary_time (W:=ℝ) t; unfold pick; scalar_time
  cases Trie.summary t with
  | none => simp only [Option.elim]; omega
  | some a =>
    have := prefer_time s a; simp only [Option.elim]; split <;> omega
theorem answer_time (i : ℕ) (r : ℝ) (s : Answer) (o : Option Bid) :
    answer.time (i,r,s,o) ≤ 95 := by
  unfold answer; scalar_time
  cases o with
  | none => simp only [Option.elim]; omega
  | some a =>
    have := absW_time a.2.1; simp only [Option.elim]; omega

end P
end
end WM.Oracle
