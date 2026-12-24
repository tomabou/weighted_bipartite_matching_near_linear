import WeightedMatching.Greedy.Repeat

namespace WM.Route.Greedy.P
open Machine Machine.Code
noncomputable section

abbrev Context := Area × ℕ
abbrev Next := (Context × ℕ) × Result
abbrev Cursor := Context × Requests
abbrev Check := (Next × Requests) × ℕ

def init : Code ℝ Greedy.init := arg.map (arg.snd.pair (atom .nil))

def stage : Code ℝ Greedy.stage :=
  let r := arg.fst.snd.snd
  (arg.fst.fst.pair ((r.binary r .plusI).pair arg.snd.fst.len)).pair arg.snd.snd

def leftover : Code ℝ (fun a : Next => Greedy.leftover a.1.1.1 a.2) :=
  arg.fst.fst.fst.fst.pair (arg.fst.fst.fst.snd.fst.pair arg.snd.fst)

def factor : Code ℝ Greedy.factor :=
  let r := arg.fst.snd.snd
  ((((nat 16).binary arg.fst.snd.fst .mulI).binary (r.binary r .plusI) .mulI).binary
    (atom .oneI) .plusI)

def check : Code ℝ (fun a : Check =>
    if decide (a.2 ≤ a.1.1.1.1.2) then (Sum.inl a.1.2 : Outcome)
    else if decide (Greedy.factor a.1.1.1.1.1*(a.1.1.1.2-a.2) ≤ a.2) then
      .inr (Greedy.peel (Greedy.leftover a.1.1.1.1.1 a.1.1.2) a.1.1.2.2)
    else .inl a.1.2) :=
  branch (arg.snd.binary arg.fst.fst.fst.fst.snd .leI) arg.fst.snd.inl
    (branch (((arg.fst.fst.fst.fst.fst.seq factor).binary
      (arg.fst.fst.fst.snd.binary arg.snd .minusI) .mulI).binary arg.snd .leI)
      ((((arg.fst.fst.seq leftover).pair arg.fst.fst.snd.snd).seq peel).inr) arg.fst.snd.inl)

def decideNext : Code ℝ (fun x : Next =>
    Greedy.decideNext x.1.1.1 x.1.1.2 x.1.2 x.2) :=
  (arg.snd.snd.seq remaining).extend ((arg.snd.seq demand).extend check)

def runBatch : Code ℝ (fun a : Cursor => Greedy.batch (Greedy.stage a.1.1) a.2) :=
  ((arg.fst.fst.seq stage).pair arg.snd).seq batch

def turn : Code ℝ (fun a : Cursor => Greedy.turn a.1.1 a.1.2 a.2) :=
  (arg.snd.seq demand).extend
    (branch (arg.snd.binary arg.fst.fst.snd .leI) arg.fst.snd.inl
      (((arg.fst.fst.pair arg.snd).pair (arg.fst.seq runBatch)).seq decideNext))

def tick : Code ℝ (fun a : Context × Outcome => Greedy.tick a.1.1 a.1.2 a.2) :=
  caseSum arg.snd ((arg.fst.fst.pair arg.snd).seq turn) arg.snd.inr

def loopCount : Code ℝ (fun x : Config => Greedy.factor x.1*x.2.1) :=
  (arg.fst.seq factor).binary arg.snd.fst .mulI

def start : Code ℝ (fun x : Config => (Sum.inl (Greedy.init x.2.2.2) : Outcome)) :=
  (arg.snd.snd.snd.seq init).inl

def solve : Code ℝ Greedy.solve :=
  times loopCount start (((arg.fst.fst.pair arg.fst.snd.snd.fst).pair arg.snd).seq tick)

theorem init_time (l : List Pair) : init.time l ≤ 48*l.length+7 := by
  apply le_trans (map_le _ _ _ 5 (by intros; scalar_time; omega))
  scalar_time; omega

theorem stage_time (x : Area) : stage.time x ≤ 15*x.2.1.length+50 := by
  have := len_le (W := ℝ) arg.snd.fst x
  unfold stage; simp only [arg,fst,snd,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps] at *; omega

theorem factor_time (x : Area) : factor.time x ≤ 160 := by
  unfold factor; simp only [arg,fst,snd,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps,nat_time]; decide

theorem loopCount_time (x : Config) : loopCount.time x ≤ 175 := by
  have := factor_time x.1
  unfold loopCount; scalar_time; omega

theorem start_time (x : Config) : start.time x ≤ 48*x.2.2.2.length+17 := by
  have := init_time x.2.2.2
  unfold start; scalar_time; omega

end
end WM.Route.Greedy.P
