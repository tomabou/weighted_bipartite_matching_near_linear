import Near.Proof.Graph

/-! A finite calculation of grades for each subprogram. Numbers on
nodes of the auxiliary trees are used for sharing during elaboration.
Only ordinary `Grade` expressions occur in the generated proof terms. -/
namespace WM.Bits.NearProof

inductive Label where
  | atom (n : Nat)
  | fork (id : Nat) (l r : Label)
  deriving Inhabited

namespace Label
def zero := atom 0
def id : Label → Nat | atom n | fork n _ _ => n
def l : Label → Label | atom _ => zero | fork _ a _ => a
def r : Label → Label | atom _ => zero | fork _ _ a => a
def rank : Label → Nat | atom n => n | fork _ _ _ => 0

/-- Widening beyond the proven limit will fail during type checking. -/
def incr (a : Label) := atom (min 9 (a.rank+1))
def product (a b : Label) :=
  if a.rank == b.rank then a.incr else atom (max a.rank b.rank)
end Label

abbrev Key := Nat × Nat
structure Info where
  input : Label := Label.zero
  result : Label := Label.zero
  readers : List Nat := []
  scheduled : Bool := false
  deriving Inhabited

/-- The argument grades for one application of a composition lemma and
the desired input/output grades of its immediate hypotheses. -/
structure Plan where
  result : Label
  params : Array Label := #[]
  calls : Array (Label × Label) := #[]
  deriving Inhabited

structure Solver where
  labels : Std.HashMap Key Label := {}
  joins : Std.HashMap Key Label := {}
  sites : Std.HashMap Nat Info := {}
  current : Nat := 0
  active : List Nat := []
  pending : List Nat := []
  localCache : Std.HashMap Key Plan := {}
  rounds : Nat := 0
  actual : Std.HashMap Nat Label := {}
  deriving Inhabited

abbrev Flow := StateM Solver

def pair (x y : Label) : Flow Label := do
  if x.id == 0 && y.id == 0 then return Label.zero
  let k := (x.id,y.id)
  if let some t := (← get).labels[k]? then return t
  let t := Label.fork ((← get).labels.size+10) x y
  modify fun s => {s with labels := s.labels.insert k t}
  return t

partial def union (x y : Label) : Flow Label := do
  if x.id == y.id || y.id == 0 then return x
  if x.id == 0 then return y
  if x.id < 10 && y.id < 10 then return Label.atom (max x.id y.id)
  let k := (min x.id y.id,max x.id y.id)
  if let some t := (← get).joins[k]? then return t
  let t ← pair (← union x.l y.l) (← union x.r y.r)
  modify fun s => {s with joins := s.joins.insert k t}
  return t

def schedule (i : Nat) : Flow Unit := do
  let info := (← get).sites.getD i {}
  unless info.scheduled do
    modify fun s => {s with sites := s.sites.insert i {info with scheduled := true},
                            pending := i::s.pending}

/-- Calls share a common input and output grade. Revisit a caller if
the inferred result of one of its callees increases. -/
def demand (i : Nat) (x : Label) : Flow Label := do
  let j := (← get).current
  let prev := (← get).sites[i]?
  let info := prev.getD {}
  let y ← union x info.input
  let readers := if info.readers.contains j then info.readers else j::info.readers
  modify fun s => {s with sites := s.sites.insert i {info with input := y, readers}}
  if prev.isNone || info.input.id != y.id then schedule i
  return info.result

def save (k : Key) (y : Label) (params : Array Label := #[])
    (calls : Array (Label × Label) := #[]) : Flow Label := do
  modify fun s => {s with localCache := s.localCache.insert k ⟨y,params,calls⟩}
  return y

end WM.Bits.NearProof
