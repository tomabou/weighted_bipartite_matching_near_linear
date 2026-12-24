import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Group.Defs

/-!
# Costed first-order pseudocode

The only data operations are the constructors of `Op`. Scalars are indices,
booleans and weights. A pair, optional value or immutable list or binary cell stores
references to its fields. Lists can be traversed only one cell at a time.
`Code` is indexed by its (uncosted) mathematical denotation. `run` evaluates
the actual code and returns a result together with the number of operations.
The evaluator computes the value by inspecting the instruction constructors.
No mathematical oracle or budget is passed to it.
-/

namespace WM
namespace Machine

/-- An evaluation result. There is no instruction lifting arbitrary results. -/
structure Run (α : Type) where
  val : α
  time : ℕ
  deriving Repr

/-- A binary cell and two references, for persistent search trees.
Constructing or opening a cell never traverses its descendants. -/
inductive BinaryCell (A : Type) where
  | empty
  | node (data : A) (left right : BinaryCell A)

def BinaryCell.parts {A : Type} : BinaryCell A → Option (A × BinaryCell A × BinaryCell A)
  | .empty => none
  | .node a l r => some (a,l,r)

/-- A single scalar operation, a projection, or an operation on one cell.
The two inputs of a binary operation are accessed through their pair.
The test on weights is the one supplied by the weight order. -/
inductive Op (W : Type) [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W] :
    {A B : Type} → (A → B) → Type 1 where
  | pass {A : Type} : Op W (fun x : A => x)
  | left {A B : Type} : Op W (fun x : A × B => x.1)
  | right {A B : Type} : Op W (fun x : A × B => x.2)
  | flag {A : Type} (b : Bool) : Op W (fun _ : A => b)
  | negB : Op W (fun x : Bool => !x)
  | andB : Op W (fun x : Bool × Bool => x.1 && x.2)
  | orB : Op W (fun x : Bool × Bool => x.1 || x.2)
  | zeroI {A : Type} : Op W (fun _ : A => (0 : ℕ))
  | oneI {A : Type} : Op W (fun _ : A => (1 : ℕ))
  | plusI : Op W (fun x : ℕ × ℕ => x.1 + x.2)
  | minusI : Op W (fun x : ℕ × ℕ => x.1 - x.2)
  | mulI : Op W (fun x : ℕ × ℕ => x.1 * x.2)
  | divI : Op W (fun x : ℕ × ℕ => x.1 / x.2)
  | leI : Op W (fun x : ℕ × ℕ => decide (x.1 ≤ x.2))
  | eqI : Op W (fun x : ℕ × ℕ => decide (x.1 = x.2))
  | zero {A : Type} : Op W (fun _ : A => (0 : W))
  | one {A : Type} : Op W (fun _ : A => (1 : W))
  | plus : Op W (fun x : W × W => x.1 + x.2)
  | minus : Op W (fun x : W × W => x.1 - x.2)
  | times : Op W (fun x : W × W => x.1 * x.2)
  | quotient (zero_rule : ∀ x : W, x / 0 = 0) : Op W (fun x : W × W => x.1 / x.2)
  | le : Op W (fun x : W × W => decide (x.1 ≤ x.2))
  | head? {A : Type} : Op W (fun x : List A => x.head?)
  | tail {A : Type} : Op W (fun x : List A => x.tail)
  | nil {A B : Type} : Op W (fun _ : A => ([] : List B))
  | cons {A : Type} : Op W (fun x : A × List A => x.1 :: x.2)
  | empty {A B : Type} : Op W (fun _ : A => (BinaryCell.empty : BinaryCell B))
  | node {A : Type} : Op W (fun x : A × BinaryCell A × BinaryCell A => BinaryCell.node x.1 x.2.1 x.2.2)
  | parts {A : Type} : Op W (@BinaryCell.parts A)
  | none {A B : Type} : Op W (fun _ : A => (Option.none : Option B))
  | some {A : Type} : Op W (fun x : A => Option.some x)
  | present {A : Type} : Op W (fun x : Option A => x.isSome)
  | getD {A : Type} : Op W (fun x : Option A × A => x.1.getD x.2)

section
variable {A B : Type}
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

/-- Control flow of a loop. `inl` continues. `inr` exits. At zero fuel
the loop returns the unmodified accumulator, tagged `inl`. -/
def iterate (f : A → Sum A B) : ℕ → A → Sum A B
  | 0, x => .inl x
  | n+1, x => match f x with
    | .inl y => iterate f n y
    | .inr y => .inr y

end

/-- Typed programs. Context extension passes a reference. The loop body
receives the outer context and the current accumulator. -/
inductive Code (W : Type) [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W] :
    {Γ A : Type} → (Γ → A) → Type 1 where
  | atom {Γ A : Type} {f : Γ → A} (a : Op W f) : Code W f
  | pair {Γ A B : Type} {f : Γ → A} {g : Γ → B} (a : Code W f) (b : Code W g) :
      Code W (fun x => (f x, g x))
  | seq {Γ A B : Type} {f : Γ → A} {g : A → B} (a : Code W f) (b : Code W g) :
      Code W (fun x => g (f x))
  | branch {Γ A : Type} {p : Γ → Bool} {f g : Γ → A} (t : Code W p) (a : Code W f) (b : Code W g) :
      Code W (fun x => if p x then f x else g x)
  | caseOpt {Γ A B : Type} {t : Γ → Option A} {f : Γ → B} {g : Γ × A → B}
      (test : Code W t) (n : Code W f) (s : Code W g) :
      Code W (fun x => (t x).elim (f x) (fun y => g (x, y)))
  | inl {Γ A B : Type} {f : Γ → A} (a : Code W f) : Code W (fun x => (Sum.inl (f x) : Sum A B))
  | inr {Γ A B : Type} {f : Γ → B} (a : Code W f) : Code W (fun x => (Sum.inr (f x) : Sum A B))
  | caseSum {Γ A B C : Type} {t : Γ → Sum A B} {f : Γ × A → C} {g : Γ × B → C}
      (test : Code W t) (a : Code W f) (b : Code W g) :
      Code W (fun x => (t x).elim (fun y => f (x, y)) (fun y => g (x, y)))
  | scan {Γ A B : Type} {l : Γ → List A} {z : Γ → B} {f : Γ × B × A → B}
      (ls : Code W l) (init : Code W z) (body : Code W f) :
      Code W (fun x => (l x).foldl (fun b a => f (x, b, a)) (z x))
  | loop {Γ A B : Type} {n : Γ → ℕ} {z : Γ → A} {f : Γ × A → Sum A B}
      (fuel : Code W n) (init : Code W z) (body : Code W f) :
      Code W (fun x => iterate (fun a => f (x, a)) (n x) (z x))

variable {Γ A B C D W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

/-- Operational meaning of a primitive. The index `f` appears only in
the type. Its agreement with these instructions is a theorem. -/
def Op.eval {A B : Type} {f : A → B} : Op W f → A → B
  | .pass, x => x
  | .left, x => x.1
  | .right, x => x.2
  | .flag b, _ => b
  | .negB, x => !x
  | .andB, x => x.1 && x.2
  | .orB, x => x.1 || x.2
  | .zeroI, _ => 0
  | .oneI, _ => 1
  | .plusI, x => x.1 + x.2
  | .minusI, x => x.1 - x.2
  | .mulI, x => x.1 * x.2
  | .divI, x => if x.2=0 then 0 else x.1 / x.2
  | .leI, x => decide (x.1 ≤ x.2)
  | .eqI, x => decide (x.1 = x.2)
  | .zero, _ => 0
  | .one, _ => 1
  | .plus, x => x.1 + x.2
  | .minus, x => x.1 - x.2
  | .times, x => x.1 * x.2
  | .quotient _, x => if x.2=0 then 0 else x.1 / x.2
  | .le, x => decide (x.1 ≤ x.2)
  | .head?, x => x.head?
  | .tail, x => x.tail
  | .nil, _ => []
  | .cons, x => x.1 :: x.2
  | .empty, _ => .empty
  | .node, x => .node x.1 x.2.1 x.2.2
  | .parts, x => x.parts
  | .none, _ => Option.none
  | .some, x => Option.some x
  | .present, x => x.isSome
  | .getD, x => x.1.getD x.2

theorem Op.eval_eq {A B : Type} {f : A → B} (a : Op W f) (x : A) :
    a.eval x = f x := by
  cases a <;> try rfl
  · by_cases h : x.2=0 <;> simp [Op.eval,h]
  · rename_i hz
    by_cases h : x.2=0
    · simp [Op.eval,h,hz]
    · simp [Op.eval,h]

/-- Division is total in Lean. We charge a zero test followed by either
a zero literal or an ordinary division. The proof argument to `quotient`
justifies this expansion and has no computational role. -/
@[simp] def Op.steps {A B : Type} {f : A → B} : Op W f → ℕ
  | .divI | .quotient _ => 2
  | _ => 1

/-- Each iteration tests the spine, reads head and tail, passes the
accumulator and element to the body, and advances. A final test costs one. -/
def runScan (f : B → A → Run B) : List A → B → Run B
  | [], b => ⟨b, 1⟩
  | a :: as, b =>
    let r := f b a
    let s := runScan f as r.val
    ⟨s.val, 6 + r.time + s.time⟩

/-- Each completed pass tests and decrements the counter, runs the
body, tests the tag, and extracts the result. -/
def runLoop (f : A → Run (Sum A B)) : ℕ → A → Run (Sum A B)
  | 0, x => ⟨.inl x, 2⟩
  | n+1, x =>
    let r := f x
    match r.val with
    | .inl y =>
      let s := runLoop f n y
      ⟨s.val, 6 + r.time + s.time⟩
    | .inr y => ⟨.inr y, 6 + r.time⟩

/-- The operational semantics. Every operation returns its own result
and charge. All compound operations execute their subprograms. -/
def Code.run {Γ A : Type} {f : Γ → A} : Code W f → Γ → Run A
  | .atom a, x => ⟨a.eval x, a.steps⟩
  | .pair p q, x =>
    let r := p.run x
    let s := q.run x
    ⟨(r.val, s.val), r.time + s.time + 1⟩
  | .seq p q, x =>
    let r := p.run x
    let s := q.run r.val
    ⟨s.val, r.time + s.time + 1⟩
  | .branch t p q, x =>
    let r := t.run x
    let s := if r.val then p.run x else q.run x
    ⟨s.val, r.time + s.time + 1⟩
  | .caseOpt t p q, x =>
    let r := t.run x
    let s := match r.val with
      | none => p.run x
      | some a => q.run (x, a)
    ⟨s.val, r.time + s.time + 3⟩
  | .inl p, x => let r := p.run x; ⟨.inl r.val, r.time + 1⟩
  | .inr p, x => let r := p.run x; ⟨.inr r.val, r.time + 1⟩
  | .caseSum t p q, x =>
    let r := t.run x
    let s := match r.val with
      | .inl a => p.run (x, a)
      | .inr a => q.run (x, a)
    ⟨s.val, r.time + s.time + 3⟩
  | .scan ls z body, x =>
    let r := ls.run x
    let s := z.run x
    let out := runScan (fun b a => body.run (x, b, a)) r.val s.val
    ⟨out.val, r.time + s.time + out.time + 1⟩
  | .loop n z body, x =>
    let r := n.run x
    let s := z.run x
    let out := runLoop (fun a => body.run (x, a)) r.val s.val
    ⟨out.val, r.time + s.time + out.time + 1⟩

end Machine
end WM
