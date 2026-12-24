import WeightedMatching.HK.IO

/-! Top-level feasibility test. Reject unbalanced or undersupplied inputs
before building a vertex list, including when isolated vertices dominate. -/
namespace WM.HK
open Machine

abbrev Plan (W : Type) := (ℕ × ℕ × ℕ) × List ℕ × Edges W
abbrev Reply (W : Type) := Option (Edges W) × RAM W

variable {W : Type}

def height (l : ℕ) := l.sqrt+1
def plan (i : Input W) (m : ℕ) : Plan W :=
  ((m,i.1.1,height i.1.1),List.range i.1.1,i.2)

def limit (m l H cnt : ℕ) :=
  2*initialCredit m l H + (2*initialCredit m l H + l+1)*cnt + 1

def firstLimit (d : Plan W) := 2*initialCredit d.1.1 d.1.2.1 d.1.2.2 + d.1.2.1 + 1
def lastLimit (d : Plan W) := limit d.1.1 d.1.2.1 1 d.1.2.2

def attempt (d : Plan W) (s : RAM W) : Result W :=
  search ((false,d.1.2.2),d.2.1) (firstLimit d) (d.2.1,[],[]) s

def complete (d : Plan W) (us : List ℕ) (s : RAM W) : Result W :=
  search ((true,1),d.2.1) (lastLimit d) (us,[],[]) (reset d.2.1 us s)

def output (E : Edges W) (r : Event W) (s : RAM W) : Reply W :=
  r.elim (fun _ => (none,s)) (fun us =>
    if us.head?.isSome then (none,s) else (some (collect E s),s))

def takeLast (d : Plan W) (us : List ℕ) (s : RAM W) : Reply W :=
  let r := complete d us s
  output d.2.2 r.1 r.2

def checkGap (d : Plan W) (us : List ℕ) (s : RAM W) : Reply W :=
  if decide (us.length*d.1.2.2 ≤ d.1.2.1) then takeLast d us s else (none,s)

def second (d : Plan W) (r : Event W) (s : RAM W) : Reply W :=
  r.elim (fun _ => (none,s)) (fun us => checkGap d us s)

def work (d : Plan W) (s : RAM W) : Reply W :=
  let r := attempt d (setup d.2.1 d.2.2 s)
  second d r.1 r.2

def allowed (i : Input W) (m : ℕ) : Bool :=
  decide (i.1.1 = i.1.2) && decide (i.1.1 ≤ m)

def gated (i : Input W) (m : ℕ) (s : RAM W) : Reply W :=
  if allowed i m then work (plan i m) s else (none,s)

def solve (i : Input W) (s : RAM W) := gated i i.2.length s

namespace P
open Machine.Code
variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def plan : Code W (fun x : Input W × ℕ => HK.plan x.1 x.2) :=
  (arg.snd.pair (arg.fst.fst.fst.pair ((arg.fst.fst.fst.seq sqrt).binary (atom .oneI) .plusI))).pair
    ((arg.fst.fst.fst.seq range).pair arg.fst.snd)

def twiceCredit : Code W (fun x : ℕ × ℕ × ℕ => 2*initialCredit x.1 x.2.1 x.2.2) :=
  (nat 2).binary ((arg.snd.snd.binary (arg.fst.binary arg.snd.fst .plusI) .mulI).binary
    arg.fst .plusI) .mulI

def firstLimit : Code W (@HK.firstLimit W) :=
  ((arg.fst.seq twiceCredit).binary arg.fst.snd.fst .plusI).binary (atom .oneI) .plusI

def lastLimit : Code W (@HK.lastLimit W) :=
  ((arg.fst.fst.pair (arg.fst.snd.fst.pair (atom .oneI))).seq twiceCredit).extend
    ((arg.snd.binary ((((arg.snd.binary arg.fst.fst.snd.fst .plusI).binary (atom .oneI)
      .plusI).binary arg.fst.fst.snd.snd .mulI)) .plusI).binary (atom .oneI) .plusI)

def attempt : Cmd W (fun (d : Plan W) s => HK.attempt d s) :=
  Cmd.onInput (f := fun d : Plan W => (((false,d.1.2.2),d.2.1), HK.firstLimit d,d.2.1,[],[]))
    ((((atom (.flag false)).pair arg.fst.snd.snd).pair arg.snd.fst).pair
    (firstLimit.pair (arg.snd.fst.pair ((atom .nil).pair (atom .nil))))) search

def complete : Cmd W (fun (x : Plan W × List ℕ) s => HK.complete x.1 x.2 s) :=
  (Cmd.onInput (arg.fst.snd.fst.pair arg.snd) reset).before <|
    Cmd.onInput ((((atom (.flag true)).pair (atom .oneI)).pair arg.fst.snd.fst).pair
      ((arg.fst.seq lastLimit).pair (arg.snd.pair ((atom .nil).pair (atom .nil))))) search

def output : Cmd W (fun (x : Edges W × Event W) s => HK.output x.1 x.2 s) :=
  .caseSum arg.snd (.pure (atom .none))
    (.branch ((arg.snd.unary .head?).unary .present) (.pure (atom .none))
      ((Cmd.onInput arg.fst.fst collect).seq (.pure (atom .some))))

def takeLast : Cmd W (fun (x : Plan W × List ℕ) s => HK.takeLast x.1 x.2 s) :=
  complete.bind (Cmd.onInput (arg.fst.fst.snd.snd.pair arg.snd) output)

def checkGap : Cmd W (fun (x : Plan W × List ℕ) s => HK.checkGap x.1 x.2 s) :=
  .branch ((arg.snd.len.binary arg.fst.fst.snd.snd .mulI).binary arg.fst.fst.snd.fst .leI)
    takeLast (.pure (atom .none))

def second : Cmd W (fun (x : Plan W × Event W) s => HK.second x.1 x.2 s) :=
  .caseSum arg.snd (.pure (atom .none)) (Cmd.onInput (arg.fst.fst.pair arg.snd) checkGap)

def work : Cmd W (fun (d : Plan W) s => HK.work d s) :=
  (Cmd.onInput arg.snd setup).before (attempt.bind second)

def test : Code W (fun x : Input W × ℕ => allowed x.1 x.2) :=
  (arg.fst.fst.fst.binary arg.fst.fst.snd .eqI).binary
    (arg.fst.fst.fst.binary arg.snd .leI) .andB

def gated : Cmd W (fun (x : Input W × ℕ) s => HK.gated x.1 x.2 s) :=
  .branch test (Cmd.onInput plan work) (.pure (atom .none))

def solve : Cmd W (@HK.solve W) := (Cmd.pure arg.snd.len).bind gated

end P
end WM.HK
