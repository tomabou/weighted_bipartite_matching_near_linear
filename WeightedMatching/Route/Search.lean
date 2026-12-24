import WeightedMatching.Route.Stack

/-! The machine keeps a cursor for each row. Successful descents do
not skip the chosen dart. An unsuccessful descent raises the height
at its end, at which point the dart can be skipped. -/
namespace WM.Route
open Machine Trie

abbrev Data := Rows × Flow × Slots
abbrev Log := List Shipment × Source × List ℕ
abbrev Cursor := Source × Path
abbrev State := Data × Log × Cursor

def rows (s : State) := s.1.1
def flow (s : State) := s.1.2.1
def room (s : State) := s.1.2.2
def sent (s : State) := s.2.1.1
def lost (s : State) := s.2.1.2.1
def journal (s : State) := s.2.1.2.2
def todo (s : State) := s.2.2.1
def stack (s : State) := s.2.2.2

def init (l : Source) (t : Slots) : State := ((.empty,.empty,t),([],[],[]),l,[])

def success (x : Settings) (s : State) (a : Token) (i j : ℕ) : State :=
  let z := put (bits x) (room s) (i,(slots x (room s) i).tail)
  ((rows s,pour x (flow s) (stack s),z),
    ((a,(i,j),stack s)::sent s,lost s,journal s),(todo s).tail,[])

def fail (s : State) (a : Token) : State :=
  (s.1,(sent s,a::lost s,journal s),(todo s).tail,[])

def climb (x : Settings) (s : State) (i : ℕ) : State :=
  ((raise x (rows s) i,s.1.2),(sent s,lost s,i::journal s),todo s,(stack s).tail)

def discard (x : Settings) (s : State) (i : ℕ) : State :=
  ((skip x (rows s) i,s.1.2),s.2)

def push (s : State) (d : Dart) : State := (s.1,s.2.1,todo s,d::stack s)

def examine (x : Settings) (s : State) (i : ℕ) :=
  (left x (rows s) i).head?.elim (climb x s i)
    (fun d => if enter x (rows s) (flow s) i d then push s d else discard x s i)

def go (x : Settings) (s : State) (a : Token) : State :=
  let i := active a.1 (stack s)
  if decide (height x+1 ≤ ht x (rows s) a.1) then fail s a
  else (slots x (room s) i).head?.elim (examine x s i) (success x s a i)

def step (x : Settings) (s : State) : State ⊕ State :=
  (todo s).head?.elim (.inr s) fun a => .inl (go x s a)

def fuel (H B S : ℕ) := 2*((H+2)*(B+2*S))+(H+2)*S+1
def solve (a : Input) :=
  (iterate (step a.1) (fuel (height a.1) a.2.1 a.2.2.1.length)
    (init a.2.2.1 a.2.2.2)).elim (fun s => s) (fun s => s)

/-- B is an upper bound on the row work that cannot be charged to the
slots themselves. With t(v)=μ(v) and degree ≤ μ(v), B can be zero. -/
def Budget (x : Settings) (V : Verts) (t : Slots) (B : ℕ) :=
  ∃ b : ℕ → ℕ, (∑ v ∈ V, b v) ≤ B ∧
    ∀ v ∈ V, (row x v).length+1 ≤ b v+2*(slots x t v).length

inductive LogOf (x : Settings) (V : Verts) (E : Edges) : Flow → List Shipment → Prop where
  | nil : LogOf x V E .empty []
  | add {f : Flow} {s : List Shipment} {a b : Token} {p : Path} :
    LogOf x V E f s → a.1 ∈ V → b.1 ∈ V →
    Walk E a.1 p b.1 → Augment x E f p → p.length ≤ height x →
    LogOf x V E (pour x f p) ((a,b,p)::s)

def used (l : List Shipment) (v : ℕ) :=
  (l.filter (fun a => decide ((endOf a).1 = v))).map (fun a => (endOf a).2)

structure Ok (x : Settings) (V : Verts) (E : Edges) (l : Source) (t : Slots) (s : State) : Prop where
  valid : Valid x V E (rows s) (flow s)
  supply : (todo s ++ (lost s ++ (sent s).map startOf)).Perm l
  demand : ∀ v ∈ V, slots x t v = (used (sent s) v).reverse ++ slots x (room s) v
  actions : LogOf x V E (flow s) (sent s)
  fresh : ∀ v ∈ V, slots x (room s) v ≠ [] → cell x (rows s) v = (0,row x v)
  missed : ∀ a ∈ lost s, height x < ht x (rows s) a.1
  path : ∀ a z, todo s = a::z → Stack x E (rows s) (flow s) a.1 (stack s) (active a.1 (stack s))
  raised : ∀ v ∈ V, 0 < ht x (rows s) v → v ∈ journal s
  recorded : ∀ v ∈ journal s, v ∈ V ∧ 0 < ht x (rows s) v

theorem init_ok (x : Settings) (V : Verts) (E : Edges) (l : Source) (t : Slots) :
    Ok x V E l t (init l t) := by
  refine ⟨init_valid _ _ _,?_,fun _ _ => ?_,.nil,?_,by simp [lost,init],?_,?_,by simp [journal,init]⟩
  · simp [todo,lost,sent,init]
  · simp [used,sent,init,room]
  · simp [cell,rows,init,lookup]
  · intros; exact Stack.empty
  · simp [rows,init]

end WM.Route
