import WeightedMatching.Route.Termination

namespace WM.Route.P
open Machine Machine.Code Trie
noncomputable section
variable {A : Type}

def head : Code ℝ Route.head := branch arg.snd arg.fst.snd.snd arg.fst.snd.fst
def tail : Code ℝ Route.tail := branch arg.snd arg.fst.snd.fst arg.fst.snd.snd
def same : Code ℝ (fun x : Edge × Edge => Route.same x.1 x.2) :=
  (arg.fst.snd.fst.binary arg.snd.snd.fst .eqI).binary
    (arg.fst.snd.snd.binary arg.snd.snd.snd .eqI) .andB

abbrev loc (A : Type) := Settings × T A × ℕ

def read : Code ℝ (fun x : loc A => get (bits x.1) x.2.1 x.2.2) :=
  (arg.fst.fst.fst.pair arg.snd).seq Trie.P.get

def write : Code ℝ (fun x : Settings × T A × ℕ × A =>
    put (bits x.1) x.2.1 x.2.2) :=
  (arg.fst.fst.fst.pair (arg.snd.fst.pair
    (arg.snd.snd.fst.pair (arg.snd.snd.snd.unary .some)))).seq Trie.P.write

def live : Code ℝ (fun x : Settings × Dart => Route.live x.1 x.2) :=
  caseOpt ((arg.fst.pair (arg.fst.snd.snd.pair arg.snd.fst.fst)).seq read)
    (atom (.flag false)) ((arg.fst.snd.fst.pair arg.snd).seq same)

def row : Code ℝ (fun x : Settings × ℕ => Route.row x.1 x.2) :=
  ((arg.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq read).binary (atom .nil) .getD

def cell : Code ℝ (fun x : Settings × Rows × ℕ => Route.cell x.1 x.2.1 x.2.2) :=
  read.binary ((atom .zeroI).pair ((arg.fst.pair arg.snd.snd).seq row)) .getD

def ht : Code ℝ (fun x : Settings × Rows × ℕ => Route.ht x.1 x.2.1 x.2.2) := cell.fst

def slots : Code ℝ (fun x : Settings × Slots × ℕ => Route.slots x.1 x.2.1 x.2.2) :=
  read.binary (atom .nil) .getD

abbrev Change := Settings × Flow × Dart

def units : Code ℝ (fun x : Change => Route.units x.1 x.2.1 x.2.2.1) :=
  ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst.fst)).seq read).binary
    arg.fst.fst.snd.snd.fst .getD

def openD : Code ℝ (fun x : Change × ℕ => Route.openD x.1.1 x.2 x.1.2.2) :=
  let c : Code ℝ (fun x : Change × ℕ => capacity x.1.1) := arg.fst.fst.fst.snd.snd.fst
  branch arg.fst.fst.fst.snd.snd.snd (arg.snd.binary c .eqI)
    (branch arg.fst.snd.snd.snd
      (((c.binary c .plusI).binary arg.snd .leI).unary .negB)
      ((arg.snd.binary (atom .zeroI) .leI).unary .negB))

def avail : Code ℝ (fun x : Change => Route.avail x.1 x.2.1 x.2.2) := units.extend openD

def alter : Code ℝ (fun x : Change => Route.alter x.1 x.2.1 x.2.2) :=
  units.extend ((arg.fst.fst.pair (arg.fst.snd.fst.pair
    (arg.fst.snd.snd.fst.fst.pair (branch arg.fst.snd.snd.snd
      (arg.snd.binary (atom .oneI) .plusI)
      (arg.snd.binary (atom .oneI) .minusI))))).seq write)

def pour : Code ℝ (fun x : Settings × Flow × Path => Route.pour x.1 x.2.1 x.2.2) :=
  scan arg.snd.snd arg.snd.fst ((arg.fst.fst.pair arg.snd).seq alter)

def skip : Code ℝ (fun x : Settings × Rows × ℕ => Route.skip x.1 x.2.1 x.2.2) :=
  cell.extend ((arg.fst.fst.pair (arg.fst.snd.fst.pair
    (arg.fst.snd.snd.pair (arg.snd.fst.pair (arg.snd.snd.unary .tail))))).seq write)

def raise : Code ℝ (fun x : Settings × Rows × ℕ => Route.raise x.1 x.2.1 x.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair
    ((ht.binary (atom .oneI) .plusI).pair ((arg.fst.pair arg.snd.snd).seq row))))).seq write

def active : Code ℝ (fun x : ℕ × Path => Route.active x.1 x.2) :=
  caseOpt (arg.snd.unary .head?) arg.fst (arg.snd.seq head)

end
end WM.Route.P
