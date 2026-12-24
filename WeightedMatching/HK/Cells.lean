import WeightedMatching.HK.Step
import WeightedMatching.RAM.Each

/-! Stateful code for reading and editing one search record at a time. -/
namespace WM.HK.P
open Machine Machine.Code
open Machine.Cmd (onInput each)
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def get : Cmd W (fun i (s : RAM W) => (s.1 i,s)) := Cmd.read.left
def mate : Cmd W (fun i (s : RAM W) => (s.2 i,s)) := Cmd.read.right

def set : Cmd W (fun (x : ℕ × Node W) (s : RAM W) =>
    ((),Machine.put s.1 x.1 x.2,s.2)) := Cmd.write.left

def occupy : Cmd W (fun e (s : RAM W) => ((),HK.occupy s e)) :=
  onInput (arg.snd.snd.fst.pair (arg.unary .some)) Cmd.write.right

def cut : Cmd W (fun i (s : RAM W) => ((),HK.cut s i)) :=
  get.bind (onInput (arg.fst.pair
    (arg.snd.fst.pair ((arg.snd.snd.fst.unary .tail).pair arg.snd.snd.snd))) set)

def raise : Cmd W (fun i (s : RAM W) => ((),HK.raise s i)) :=
  get.bind (onInput (arg.fst.pair
    ((arg.snd.fst.binary (atom .oneI) .plusI).pair (arg.snd.snd.snd.pair arg.snd.snd.snd))) set)

def mark : Cmd W (fun i (s : RAM W) => ((),HK.mark s i)) :=
  get.bind (onInput (arg.fst.pair ((atom .oneI).pair arg.snd.snd)) set)

def enter : Cmd W (fun (x : Mode × ℕ) (s : RAM W) => (false,HK.enter x.1 s x.2)) :=
  (Cmd.branch arg.fst.fst
    ((onInput arg.snd mark).seq (Cmd.pure (atom (.flag false))))
    (Cmd.pure (atom (.flag false)))).changeFun (by
      intro x s
      simp only [HK.enter,effSeq]
      split <;> rfl)

def retreat : Cmd W (fun (x : Mode × ℕ) (s : RAM W) => (false,HK.retreat x.1 s x.2)) :=
  (Cmd.branch arg.fst.fst (Cmd.pure (atom (.flag false)))
    ((onInput arg.snd raise).seq (Cmd.pure (atom (.flag false))))).changeFun (by
      intro x s
      simp only [HK.retreat,effSeq]
      split <;> rfl)

def startLabel : Code W (fun x : List ℕ × ℕ => HK.startLabel x.1 x.2) :=
  .caseOpt (arg.fst.unary .head?) (atom .zeroI)
    (.branch (arg.snd.binary arg.fst.snd .eqI) (atom .oneI) (atom .zeroI))

def resetOne : Cmd W (fun (x : List ℕ × ℕ) (s : RAM W) => ((),HK.resetOne x.1 s x.2)) :=
  (onInput arg.snd get).bind (onInput
    (arg.fst.snd.pair ((arg.fst.seq startLabel).pair (arg.snd.snd.snd.pair arg.snd.snd.snd))) set)

def reset : Cmd W (fun (x : List ℕ × List ℕ) (s : RAM W) => (false,HK.reset x.1 x.2 s)) :=
  each arg.fst (onInput (arg.fst.snd.pair arg.snd) resetOne)

def restart : Cmd W (fun (x : Config × List ℕ) (s : RAM W) =>
    (false,HK.restart x.1.1 x.1.2 x.2 s)) :=
  (Cmd.branch arg.fst.fst.fst (onInput (arg.fst.snd.pair arg.snd) reset)
    (Cmd.pure (atom (.flag false)))).changeFun (by intro x s; unfold HK.restart; split <;> rfl)

macro "cell_time" : tactic =>
  `(tactic| simp only [Cmd.time_changeFun, Cmd.time_pure, Cmd.time_read, Cmd.time_write,
    Cmd.time_left, Cmd.time_right, Cmd.time_seq, Cmd.time_bind, Cmd.time_before, Cmd.time_branch,
    Cmd.time_caseOpt, Cmd.time_onInput, effSeq, effBind, arg, fst, snd, unary, binary, extend,
    time_seq, time_pair, time_atom,WM.Machine.Op.steps, time_branch, time_inl, time_inr, time_caseOpt,
    time_caseSum, time_castFun, nat_time])

theorem cut_time (i : ℕ) (s : RAM W) : cut.time i s ≤ 65 := by
  unfold cut get set
  cell_time
  omega

theorem occupy_time (e : Edge W) (s : RAM W) : occupy.time e s ≤ 26 := by
  unfold occupy
  cell_time
  omega

theorem enter_time (m : Mode) (i : ℕ) (s : RAM W) : enter.time (m,i) s ≤ 80 := by
  unfold enter mark set get
  cell_time
  split <;> omega

theorem retreat_time (m : Mode) (i : ℕ) (s : RAM W) : retreat.time (m,i) s ≤ 85 := by
  unfold retreat raise set get
  cell_time
  split <;> omega

theorem start_time (us : List ℕ) (i : ℕ) :
    (startLabel (W := W)).time (us,i) ≤ 24 := by
  unfold startLabel
  cell_time
  cases us.head? with
  | none => simp
  | some u => simp only [Option.elim]; split <;> omega

theorem reset_time (vs us : List ℕ) (s : RAM W) :
    reset.time (vs,us) s ≤ 140*vs.length+7 := by
  unfold reset
  apply le_trans (Cmd.each_le _ _ _ _ 113 ?_)
  · cell_time; omega
  · intro i _ t
    have := start_time (W := W) us i
    unfold resetOne get set
    cell_time
    omega

theorem restart_time (x : Config) (us : List ℕ) (s : RAM W) :
    restart.time (x,us) s ≤ (if x.1.1 then 140*x.2.length else 0)+32 := by
  have := reset_time x.2 us s
  unfold restart
  cell_time
  split <;> omega

end WM.HK.P
