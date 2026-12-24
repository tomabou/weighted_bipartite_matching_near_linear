import WeightedMatching.Trie.Programs

/-! Small-graph pricing, §9.4. Each binary digit doubles the two
residual capacities and then increases both by one on selected edges.
Of the two newly available directions, at most one has positive reduced
gain. A primal-dual shortest path search handles that direction.
Alternatives store the residual table after sending one unit from the
source to a reached vertex. Persistent radix trees share unaffected cells. -/
namespace WM.Circ
open Machine

abbrev Item (W : Type) := Edge W × ℕ
abbrev Graph (W : Type) := List (Item W)
abbrev Arc (W : Type) := Item W × Bool
abbrev Cap := ℕ × ℕ
abbrev Table := Trie.T Cap
abbrev Price (W : Type) := Trie.T W
abbrev State (W : Type) := Table × Price W
abbrev Front := List (ℕ × Table)
abbrev Search (W : Type) := Front × Price W
abbrev Work (W : Type) := ℕ × Graph W × Table × Arc W

variable {W : Type}

def key (e : Item W) := number e.1
def tail (a : Arc W) := if a.2 then src a.1.1 else dst a.1.1
def head (a : Arc W) := if a.2 then dst a.1.1 else src a.1.1
def caps (n : ℕ) (C : Table) (e : Item W) := Trie.lookup n C (key e) (0,0)
def left (n : ℕ) (C : Table) (a : Arc W) :=
  if a.2 then (caps n C a.1).1 else (caps n C a.1).2

def sendCap (b : Bool) (c : Cap) : Cap :=
  if b then (c.1-1,c.2+1) else (c.1+1,c.2-1)

def send (n : ℕ) (C : Table) (a : Arc W) : Table :=
  Trie.set Trie.first n C (key a.1) (some (sendCap a.2 (caps n C a.1)))

def inc (n : ℕ) (C : Table) (e : Item W) : Table :=
  let b := caps n C e
  Trie.set Trie.first n C (key e) (some (b.1+1,b.2+1))

def double (n : ℕ) (E : Graph W) (C : Table) : Table :=
  E.foldl (fun t e =>
    let b := caps n C e
    Trie.set Trie.first n t (key e) (some (2*b.1,2*b.2))) BinaryCell.empty

def lookup (R : Front) (v : ℕ) : Option Table :=
  R.foldl (fun z i => if decide (i.1 = v) then some i.2 else z) none

def eligible (n : ℕ) (C : Table) (R : Front) (a : Arc W) : Bool :=
  decide (1 ≤ left n C a) && (lookup R (tail a)).isSome && !(lookup R (head a)).isSome

def digit (j b : ℕ) := decide (b/j = (b/j/2)*2+1)

variable [Zero W] [Sub W]

def val (n : ℕ) (p : Price W) (i : ℕ) : W := Trie.lookup n p i 0
def red (n : ℕ) (p : Price W) (e : Item W) :=
  wt e.1 - (val n p (src e.1) - val n p (dst e.1))

def gain (n : ℕ) (p : Price W) (a : Arc W) :=
  if a.2 then red n p a.1 else 0-red n p a.1

def shift (n : ℕ) (R : Front) (p : Price W) (d : W) : Price W :=
  R.foldl (fun t i => Trie.set Trie.first n t i.1 (some (val n p i.1 - d))) p

variable [LinearOrder W]

def orient (n : ℕ) (p : Price W) (e : Item W) : Arc W := (e,decide (0 ≤ red n p e))

def prefer (n : ℕ) (C : Table) (s : Search W) (o : Option (Arc W)) (a : Arc W) :=
  if eligible n C s.1 a then
    o.elim (some a) fun b => if decide (gain n s.2 a ≤ gain n s.2 b) then o else some a
  else o

def best (n : ℕ) (E : Graph W) (C : Table) (s : Search W) : Option (Arc W) :=
  E.foldl (fun o e => prefer n C s (prefer n C s o (e,true)) (e,false)) none

def finish (n : ℕ) (C : Table) (a : Arc W) (s : Search W) : State W :=
  (inc n C a.1,shift n s.1 s.2 (gain n s.2 a))

def extend (n : ℕ) (s : Search W) (b : Arc W) : Search W :=
  let t := (lookup s.1 (tail b)).getD BinaryCell.empty
  ((head b,send n t b) :: s.1,shift n s.1 s.2 (0-gain n s.2 b))

def step (I : Work W) (s : Search W) : Search W ⊕ State W :=
  let n := I.1
  let E := I.2.1
  let C := I.2.2.1
  let a := I.2.2.2
  (lookup s.1 (tail a)).elim
    ((best n E C s).elim (.inr (finish n C a s)) fun b =>
      if decide (gain n s.2 a ≤ 0 - gain n s.2 b) then .inr (finish n C a s)
      else .inl (extend n s b))
    (fun t => .inr (send n (inc n t a.1) a,s.2))

def raise (n : ℕ) (E : Graph W) (s : State W) (e : Item W) : State W :=
  let a := orient n s.2 e
  (iterate (step (n,E,s.1,a)) (2*E.length+1) ([(head a,s.1)],s.2)).elim (fun _ => s) id

def tick (n : ℕ) (E : Graph W) (x : ℕ × State W) : ℕ × State W :=
  let j := x.1 / 2
  (j,E.foldl (fun s e => if digit j e.2 then raise n E s e else s)
    (double n E x.2.1,x.2.2))

def run (n : ℕ) (E : Graph W) : State W :=
  ((tick n E)^[n] (2^n,BinaryCell.empty,BinaryCell.empty)).2

end WM.Circ
