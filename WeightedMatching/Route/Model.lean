import WeightedMatching.Trie.Table
import WeightedMatching.History
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Perm.Basic

/-!
# Bounded height routing

A channel is a numbered undirected edge stored once. A dart orients
it for one traversal. Sources and sink slots are individual tokens.
The switch `erase` selects irreversible edge removal (§10.1) or
integer residual capacities (§11.2).
-/
namespace WM.Route
open Machine Trie

abbrev Edge := ℕ × ℕ × ℕ
abbrev Dart := Edge × Bool
abbrev Token := ℕ × ℕ
abbrev Path := List Dart
abbrev Shipment := Token × Token × Path
abbrev Row := ℕ × Path
abbrev Edges := Finset Edge
abbrev Verts := Finset ℕ
abbrev Slots := T (List ℕ)
abbrev Rows := T Row
abbrev Flow := T ℕ
abbrev Adj := T Path × T Edge
abbrev Settings := (ℕ × ℕ × ℕ × Bool) × Adj
abbrev Source := List Token
abbrev Input := Settings × ℕ × Source × Slots

def bits (x : Settings) := x.1.1
def height (x : Settings) := x.1.2.1
def capacity (x : Settings) := x.1.2.2.1
def erase (x : Settings) := x.1.2.2.2

def tail (d : Dart) := if d.2 then d.1.2.1 else d.1.2.2
def head (d : Dart) := if d.2 then d.1.2.2 else d.1.2.1
def rev (d : Dart) : Dart := (d.1,!d.2)
@[simp] theorem tail_rev (d : Dart) : tail (rev d) = head d := by cases h : d.2 <;> simp [rev,tail,head,h]
@[simp] theorem head_rev (d : Dart) : head (rev d) = tail d := by cases h : d.2 <;> simp [rev,tail,head,h]
@[simp] theorem rev_rev (d : Dart) : rev (rev d) = d := by simp [rev]

def same (a b : Edge) := decide (a.2.1 = b.2.1) && decide (a.2.2 = b.2.2)
def live (x : Settings) (d : Dart) :=
  (get (bits x) x.2.2 d.1.1).elim false (same d.1)
def row (x : Settings) (i : ℕ) := lookup (bits x) x.2.1 i []
def cell (x : Settings) (r : Rows) (i : ℕ) := lookup (bits x) r i (0,row x i)
def ht (x : Settings) (r : Rows) (i : ℕ) := (cell x r i).1
def left (x : Settings) (r : Rows) (i : ℕ) := (cell x r i).2
def slots (x : Settings) (s : Slots) (i : ℕ) := lookup (bits x) s i []
def units (x : Settings) (f : Flow) (e : Edge) := lookup (bits x) f e.1 (capacity x)

def openD (x : Settings) (j : ℕ) (d : Dart) :=
  if erase x then decide (j = capacity x)
  else if d.2 then !(decide (capacity x+capacity x ≤ j)) else !(decide (j ≤ 0))

def avail (x : Settings) (f : Flow) (d : Dart) := openD x (units x f d.1) d

def alter (x : Settings) (f : Flow) (d : Dart) :=
  let j := units x f d.1
  put (bits x) f (d.1.1,if d.2 then j+1 else j-1)

def pour (x : Settings) (f : Flow) (p : Path) := p.foldl (alter x) f

def enter (x : Settings) (r : Rows) (f : Flow) (i : ℕ) (d : Dart) :=
  live x d && avail x f d && !(decide (ht x r i ≤ ht x r (head d)))

def skip (x : Settings) (r : Rows) (i : ℕ) :=
  put (bits x) r (i,ht x r i,(left x r i).tail)
def raise (x : Settings) (r : Rows) (i : ℕ) :=
  put (bits x) r (i,ht x r i+1,row x i)

structure Layout (x : Settings) (V : Verts) (E : Edges) : Prop where
  pos : 0 < capacity x
  vertex : ∀ v ∈ V, v < 2^bits x
  edge : ∀ e ∈ E, e.1 < 2^bits x
  unique : ∀ e ∈ E, ∀ a ∈ E, e.1 = a.1 → e = a
  src : ∀ d : Dart, d.1 ∈ E → tail d ∈ V
  present : ∀ d : Dart, d.1 ∈ E → d ∈ row x (tail d) ∧ live x d
  incident : ∀ v ∈ V, ∀ d ∈ row x v, live x d → d.1 ∈ E ∧ tail d = v

variable {x : Settings} {V : Verts} {E : Edges} {i v : ℕ} {d : Dart} {e : Edge}

theorem Layout.dst (g : Layout x V E) (d : Dart) (h : d.1 ∈ E) : head d ∈ V :=
  tail_rev d ▸ g.src (rev d) h

theorem Layout.ends (g : Layout x V E) (e : Edge) (h : e ∈ E) :
    e.2.1 ∈ V ∧ e.2.2 ∈ V := ⟨g.src (e,true) h,g.src (e,false) h⟩

/-- Paths on the stack are stored in reverse chronological order. -/
inductive Walk (E : Edges) (u : ℕ) : Path → ℕ → Prop where
  | nil : Walk E u [] u
  | step {d : Dart} {p : Path} : Walk E u p (tail d) → d.1 ∈ E → Walk E u (d::p) (head d)

theorem Walk.mem {u v : ℕ} {p : Path} (h : Walk E u p v) : ∀ d ∈ p, d.1 ∈ E := by
  induction h with
  | nil => simp
  | step _ hd ih =>
    intro a ha; rcases List.mem_cons.mp ha with rfl|ha
    · exact hd
    · exact ih _ ha

def active (u : ℕ) (p : Path) := p.head?.elim u head

theorem Walk.last {u v : ℕ} {p : Path} (h : Walk E u p v) : active u p = v := by
  cases h <;> rfl

def startOf (s : Shipment) := s.1
def endOf (s : Shipment) := s.2.1
def steps (s : Shipment) := s.2.2

end WM.Route
