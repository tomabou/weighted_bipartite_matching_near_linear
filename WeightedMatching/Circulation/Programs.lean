import WeightedMatching.Circulation.Algorithm

/-! Control and table operations for binary capacity scaling. No
circulation, shortest path, or capacity update is a primitive. -/
namespace WM.Circ.Program
open Machine Machine.Code

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def key : Code W (@Circ.key W) := arg.fst.fst
def tail : Code W (@Circ.tail W) := branch arg.snd arg.fst.fst.snd.fst arg.fst.fst.snd.snd.fst
def head : Code W (@Circ.head W) := branch arg.snd arg.fst.fst.snd.snd.fst arg.fst.fst.snd.fst

def caps : Code W (fun x : ℕ × Table × Item W => Circ.caps x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.seq key))).seq Trie.P.get).binary
    ((atom .zeroI).pair (atom .zeroI)) .getD

def left : Code W (fun x : ℕ × Table × Arc W => Circ.left x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq caps).extend
    (branch arg.fst.snd.snd.snd arg.snd.fst arg.snd.snd)

def sendCap : Code W (fun x : Bool × Cap => Circ.sendCap x.1 x.2) :=
  branch arg.fst ((arg.snd.fst.binary (atom .oneI) .minusI).pair
    (arg.snd.snd.binary (atom .oneI) .plusI))
    ((arg.snd.fst.binary (atom .oneI) .plusI).pair (arg.snd.snd.binary (atom .oneI) .minusI))

def send : Code W (fun x : ℕ × Table × Arc W => Circ.send x.1 x.2.1 x.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair ((arg.snd.snd.fst.seq key).pair
    (((arg.snd.snd.snd.pair ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq caps)).seq
      sendCap).unary .some)))).seq Trie.P.write

def inc : Code W (fun x : ℕ × Table × Item W => Circ.inc x.1 x.2.1 x.2.2) :=
  caps.extend ((arg.fst.fst.pair (arg.fst.snd.fst.pair ((arg.fst.snd.snd.seq key).pair
    (((arg.snd.fst.binary (atom .oneI) .plusI).pair
      (arg.snd.snd.binary (atom .oneI) .plusI)).unary .some)))).seq Trie.P.write)

abbrev Double (W : Type) := ℕ × Graph W × Table

def double : Code W (fun x : Double W => Circ.double x.1 x.2.1 x.2.2) :=
  scan (B := Table) (A := Item W) arg.snd.fst (atom .empty)
    (((arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd.snd)).seq caps).extend
      ((arg.fst.fst.fst.pair (arg.fst.snd.fst.pair ((arg.fst.snd.snd.seq key).pair
        ((((nat 2).binary arg.snd.fst .mulI).pair
          ((nat 2).binary arg.snd.snd .mulI)).unary .some)))).seq Trie.P.write))

def lookup : Code W (fun x : Front × ℕ => Circ.lookup x.1 x.2) :=
  scan (B := Option Table) (A := ℕ × Table) arg.fst (atom .none)
    (branch (arg.snd.snd.fst.binary arg.fst.snd .eqI) (arg.snd.snd.snd.unary .some) arg.snd.fst)

def eligible : Code W (fun x : ℕ × Table × Front × Arc W =>
    Circ.eligible x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (((atom .oneI).binary ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)).seq left) .leI).binary
    (((arg.snd.snd.fst.pair (arg.snd.snd.snd.seq tail)).seq lookup).unary .present) .andB).binary
    ((((arg.snd.snd.fst.pair (arg.snd.snd.snd.seq head)).seq lookup).unary .present).unary .negB) .andB

def digit : Code W (fun x : ℕ × ℕ => Circ.digit x.1 x.2) :=
  (arg.snd.binary arg.fst .divI).extend (arg.snd.binary
    (((arg.snd.binary (nat 2) .divI).binary (nat 2) .mulI).binary (atom .oneI) .plusI) .eqI)

def val : Code W (fun x : ℕ × Price W × ℕ => Circ.val x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary (atom .zero) .getD

def red : Code W (fun x : ℕ × Price W × Item W => Circ.red x.1 x.2.1 x.2.2) :=
  arg.snd.snd.fst.snd.snd.snd.binary
    (((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst.snd.fst)).seq val).binary
      ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst.snd.snd.fst)).seq val) .minus) .minus

def gain : Code W (fun x : ℕ × Price W × Arc W => Circ.gain x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq red).extend
    (branch arg.fst.snd.snd.snd arg.snd ((atom .zero).binary arg.snd .minus))

abbrev Shift (W : Type) := ℕ × Front × Price W × W

def shift : Code W (fun x : Shift W => Circ.shift x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  scan (B := Price W) (A := ℕ × Table) arg.snd.fst arg.snd.snd.fst
    ((arg.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair
      ((((arg.fst.fst.pair (arg.fst.snd.snd.fst.pair arg.snd.snd.fst)).seq val).binary
        arg.fst.snd.snd.snd .minus).unary .some)))).seq Trie.P.write)

def orient : Code W (fun x : ℕ × Price W × Item W => Circ.orient x.1 x.2.1 x.2.2) :=
  arg.snd.snd.pair ((atom .zero).binary red .le)

end WM.Circ.Program
