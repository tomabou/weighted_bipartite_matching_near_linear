import WeightedMatching.Transfer.SearchCode
namespace WM.Route.Transfer.P
open Machine Machine.Code Cut
open Game (Finder Message Split)
noncomputable section

def real : Code ℝ Transfer.real := arg.map (arg.snd.fst.snd.pair arg.snd.snd.fst.snd)
def ids : Code ℝ Transfer.ids := arg.map arg.snd.snd
def matching : Code ℝ Transfer.matching :=
  (((arg.fst.seq ids).pair (arg.snd.fst.seq ids)).seq zip).append (arg.snd.snd.seq real)

abbrev Add := (Game.Env × Trace) × Message × Delivery

def freeStart {A : Type} : Code ℝ (fun _ : A => Transfer.freeStart) :=
  Game.P.blank.pair ((atom .nil).pair (atom .nil))

def add : Code ℝ (fun y : Add => Transfer.add y.1.1 y.1.2 y.2.1 y.2.2) :=
  (((arg.fst.fst.pair arg.fst.snd.fst).pair
    (arg.snd.fst.pair (arg.snd.snd.seq matching))).seq Game.P.respond).pair
    (((arg.snd.snd.fst.append arg.snd.snd.snd.fst).append arg.fst.snd.snd.fst).pair
      (arg.snd.snd.snd.snd.append arg.fst.snd.snd.snd))

def runRound : Code ℝ (fun y : (Plan × Book) × Message => Transfer.runRound y.1.1 y.1.2 y.2) :=
  arg.fst.fst.pair
    (((arg.fst.snd.pair arg.snd.fst.fst).seq assign).pair
      ((arg.fst.snd.pair arg.snd.fst.snd).seq assign)) |>.seq search

abbrev Finish := (Instance × Trace) × Message

def respond : Code ℝ (fun y : Finish => Transfer.respond y.1.1 y.1.2 y.2) :=
  caseSum ((((arg.fst.fst.fst.snd.pair arg.fst.fst.snd.fst).pair arg.snd)).seq runRound)
    ((((arg.fst.fst.fst.fst.fst.pair arg.fst.fst.snd).pair
      (arg.fst.snd.pair arg.snd)).seq add).inl) arg.snd.inr

variable {F : Finder}
def turn (p : Code ℝ F) : Code ℝ (fun y : Instance × Running => Transfer.turn F y.1 y.2) :=
  caseSum arg.snd ((arg.fst.fst.pair arg.snd).seq
    (((arg.fst.fst.fst.pair (arg.fst.snd.snd.pair arg.snd.fst)).seq (Game.P.request p)).extend
      respond)) arg.snd.inr

def play (p : Code ℝ F) : Code ℝ (Transfer.play F) :=
  times (arg.fst.fst.seq Game.P.rounds) freeStart.inl (turn p)
def start : Code ℝ Transfer.start :=
  arg.pair ((arg.snd.snd.fst.fst.fst.pair arg.snd.snd.snd).seq copies)
def top (p : Code ℝ F) : Code ℝ (Transfer.top F) := start.seq (play p)

theorem real_time (l : List Shipment) : real.time l ≤ 63*l.length+7 := by
  apply le_trans (map_le _ _ _ 20 (by intros; scalar_time; omega)); scalar_time; omega
theorem ids_time (l : Source) : ids.time l ≤ 48*l.length+7 := by
  apply le_trans (map_le _ _ _ 5 (by intros; scalar_time; omega)); scalar_time; omega
theorem matching_time (q : Delivery) :
    matching.time q ≤ 176*q.1.length+48*q.2.1.length+63*q.2.2.length+70 := by
  have := real_time q.2.2
  have := ids_time q.1
  have := ids_time q.2.1
  have := zip_time (W := ℝ) (Transfer.ids q.1) (Transfer.ids q.2.1)
  apply le_trans (append_le _ _ _)
  scalar_time; rw [List.length_zip]
  simp only [Transfer.ids,List.length_map] at *
  omega

theorem add_time (x : Game.Env) (s : Trace) (b : Message) (q : Delivery) :
    add.time ((x,s),b,q) ≤
      Game.P.respond.time ((x,s.1),b,Transfer.matching q) +
      300*(q.1.length+q.2.1.length+q.2.2.length+1) := by
  let u : Add := ((x,s),b,q)
  have := matching_time q
  have := append_le (W := ℝ) arg.snd.snd.fst arg.snd.snd.snd.fst u
  have := append_le (W := ℝ) (arg.snd.snd.fst.append arg.snd.snd.snd.fst) arg.fst.snd.snd.fst u
  have := append_le (W := ℝ) arg.snd.snd.snd.snd arg.fst.snd.snd.snd u
  unfold add
  simp only [arg,fst,snd,time_atom,WM.Machine.Op.steps,time_seq,time_pair,List.length_append,u] at *
  omega

end
end WM.Route.Transfer.P
