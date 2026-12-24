import WeightedMatching.Trie.Winner
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Fixed-depth forests with weighted links

At each height an item belongs to exactly one parent. Its address in the
parent's queue is its own index. The distinguished parent 0 can collect
unused slots. Each level contains sparse maps of links and queues.
The height is fixed when compiling the program.
-/
namespace WM.Wire
open Machine Trie

abbrev Hit (W : Type) := ℕ × W
abbrev Raw (W : Type) := Option (Hit W)
abbrev Queue (W : Type) := Trie.T (Hit W)
abbrev Tag (W : Type) := W × W
abbrev Link (W : Type) := ℕ × W × Tag W
abbrev Layer (W : Type) := Trie.T (Link W) × Trie.T (Queue W)

def Bank (W : Type) : ℕ → Type
  | 0 => Queue W
  | h+1 => Layer W × Bank W h

abbrev Values (W : Type) := ℕ → Raw W

def blank (W : Type) : (h : ℕ) → Bank W h
  | 0 => (.empty : Queue W)
  | h+1 => ((.empty,.empty),blank W h)

variable {W : Type}

def queue (n : ℕ) (l : Layer W) (j : ℕ) : Queue W := lookup n l.2 j .empty
def values (n : ℕ) (l : Layer W) : Values W := fun j => summary (queue n l j)

variable [Field W] [LinearOrder W]

def nilLink : Link W := (0,1,0,0)
def readLink (n : ℕ) (l : Layer W) (i : ℕ) : Link W := lookup n l.1 i nilLink

def cmp (x : Hit W × Hit W) := decide (x.2.2 ≤ x.1.2)
def choose : Join (Hit W) := better cmp

def absorb (a : Link W) (x : Tag W) : Tag W :=
  (a.2.2.1 + a.2.1*x.1, a.2.2.2 + |a.2.1| * x.2)

/-- A hit with score s becomes eligible exactly when the incoming
mass reaches -s. Normalize into the parent's units. -/
def convert (a : Link W) (r : Raw W) : Raw W :=
  r.map fun x => (x.1,(x.2+a.2.2.2)/|a.2.1|)

def atNode (n : ℕ) : {h : ℕ} → Bank W h → ℕ → Tag W
  | 0, _, _ => (0,0)
  | _+1, (l,u), i => let a := readLink n l i; absorb a (atNode n u a.1)

def winner : {h : ℕ} → Bank W h → Raw W
  | 0, t => summary t
  | _+1, (_,u) => winner u

def install (n : ℕ) (l : Layer W) (i : ℕ) (x : Link W) : Layer W :=
  (Trie.set first n l.1 i (some x),l.2)

def adjust (n : ℕ) (l : Layer W) (i : ℕ) (r : Raw W) : Layer W :=
  let a := readLink n l i
  let t := Trie.set choose n (queue n l a.1) i (convert a r)
  (l.1,Trie.set first n l.2 a.1 (some t))

def write (n : ℕ) : {h : ℕ} → Bank W h → ℕ → Raw W → Bank W h
  | 0, t, i, r => Trie.set choose n t i r
  | _+1, (l,u), i, r =>
    let j := (readLink n l i).1
    let l' := adjust n l i r
    (l',write n u j (values n l' j))

def Ok (n : ℕ) (a : Link W) := a.1 < 2^n ∧ a.2.1 ≠ 0

structure LayerRep (n : ℕ) (l : Layer W) (R : Values W) : Prop where
  ok : ∀ i < 2^n, Ok n (readLink n l i)
  built : ∀ j < 2^n, Built choose n (queue n l j)
  entry : ∀ j < 2^n, ∀ i < 2^n, get n (queue n l j) i =
    if (readLink n l i).1 = j then convert (readLink n l i) (R i) else none

def Rep (n : ℕ) : {h : ℕ} → Bank W h → Values W → Prop
  | 0, t, R => Built choose n t ∧ ∀ i < 2^n, get n t i = R i
  | _+1, (l,u), R => LayerRep n l R ∧ Rep n u (values n l)

variable {n h : ℕ} {l : Layer W} {u : Bank W h} {R : Values W} {i j : ℕ} {a : Link W}
omit [LinearOrder W] in
theorem nil_ok (n : ℕ) : Ok n (nilLink : Link W) := ⟨by exact Nat.two_pow_pos n,one_ne_zero⟩

theorem initial (n h : ℕ) : Rep n (blank W h) (fun _ => none) := by
  induction h with
  | zero => exact ⟨built_empty rfl n,fun _ _ => get_empty _ _⟩
  | succ h ih =>
    rw [blank,Rep]
    constructor
    · constructor
      · intro i _
        simpa only [readLink,lookup,get_empty,Option.getD_none] using (nil_ok (W := W) n)
      · intro j _
        simpa only [queue,lookup,get_empty,Option.getD_none] using
          (built_empty (f := @choose W _) rfl n)
      · intro j _ i _
        simp [queue,lookup,convert]
    · unfold values
      simpa only [queue,lookup,get_empty,Option.getD_none,summary_empty] using ih

end WM.Wire
