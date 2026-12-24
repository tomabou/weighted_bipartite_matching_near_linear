import WeightedMatching.RAM.Code
import Mathlib.Data.Real.Basic

/-!
# Observing scalar operations

The trace is used only in the proof about binary lengths. It records inputs
and outputs of numeric instructions, indices of array accesses and loop
counters. Data movement introduces no new scalar. The selected path and
all intermediate arguments are read from `run` itself.
-/
namespace WM.Machine
noncomputable section

def Op.scalars {A B : Type} {f : A → B} : Op ℝ f → A → List ℝ
  | .zeroI, _ | .zero, _ => [0]
  | .oneI, _ | .one, _ => [1]
  | .plusI, x => [x.1,x.2,↑(x.1+x.2)]
  | .minusI, x => [x.1,x.2,↑(x.1-x.2)]
  | .mulI, x => [x.1,x.2,↑(x.1*x.2)]
  | .divI, x => [x.1,x.2,↑(x.1/x.2)]
  | .leI, x | .eqI, x => [x.1,x.2]
  | .plus, x => [x.1,x.2,x.1+x.2]
  | .minus, x => [x.1,x.2,x.1-x.2]
  | .times, x => [x.1,x.2,x.1*x.2]
  | .quotient _, x => [x.1,x.2,x.1/x.2]
  | .le, x => [x.1,x.2]
  | _, _ => []

def scanTrace {A B : Type} (p : B → A → Run B) (emit : B → A → List ℝ) :
    List A → B → List ℝ
  | [], _ => []
  | a::as, b => emit b a ++ scanTrace p emit as (p b a).val

def loopTrace {A B : Type} (p : A → Run (A ⊕ B)) (emit : A → List ℝ) :
    ℕ → A → List ℝ
  | 0, _ => [0]
  | n+1, a => [(↑(n+1):ℝ),n] ++ (emit a ++ match (p a).val with
    | .inl b => loopTrace p emit n b
    | .inr _ => [])

def Code.trace {Γ A : Type} {f : Γ → A} : Code ℝ f → Γ → List ℝ
  | .atom a, x => a.scalars x
  | .pair p q, x => p.trace x ++ q.trace x
  | .seq p q, x => p.trace x ++ q.trace (p.run x).val
  | .branch c p q, x => c.trace x ++ if (c.run x).val then p.trace x else q.trace x
  | .caseOpt c p q, x => c.trace x ++ match (c.run x).val with
    | none => p.trace x
    | some a => q.trace (x,a)
  | .inl p, x => p.trace x
  | .inr p, x => p.trace x
  | .caseSum c p q, x => c.trace x ++ match (c.run x).val with
    | .inl a => p.trace (x,a)
    | .inr b => q.trace (x,b)
  | .scan l z p, x => l.trace x ++ z.trace x ++
      scanTrace (fun b a => p.run (x,b,a)) (fun b a => p.trace (x,b,a)) (l.run x).val (z.run x).val
  | .loop n z p, x => n.trace x ++ z.trace x ++
      loopTrace (fun a => p.run (x,a)) (fun a => p.trace (x,a)) (n.run x).val (z.run x).val

def Cmd.trace {σ Γ A : Type} {f : Effect σ Γ A} : Cmd ℝ f → Γ → σ → List ℝ
  | .pure p, x, _ => p.trace x
  | .read, i, _ => [i]
  | .write, x, _ => [x.1]
  | .left p, x, s => p.trace x s.1
  | .right p, x, s => p.trace x s.2
  | .seq p q, x, s =>
    let r := p.run x s
    p.trace x s ++ q.trace r.val.1 r.val.2
  | .bind p q, x, s =>
    let r := p.run x s
    p.trace x s ++ q.trace (x,r.val.1) r.val.2
  | .branch c p q, x, s =>
    c.trace x ++ if (c.run x).val then p.trace x s else q.trace x s
  | .caseOpt c p q, x, s => c.trace x ++ match (c.run x).val with
    | none => p.trace x s
    | some a => q.trace (x,a) s
  | .caseSum c p q, x, s => c.trace x ++ match (c.run x).val with
    | .inl a => p.trace (x,a) s
    | .inr b => q.trace (x,b) s
  | .scan l z p, x, s =>
    l.trace x ++ z.trace x ++ scanTrace
      (fun a b => let u := p.run (x,a.1,b) a.2; ⟨u.val,u.time+3⟩)
      (fun a b => p.trace (x,a.1,b) a.2) (l.run x).val ((z.run x).val,s)
  | .loop n z p, x, s =>
    n.trace x ++ z.trace x ++ loopTrace
      (fun a => let u := p.run (x,a.1) a.2; ⟨nextState u.val,u.time+8⟩)
      (fun a => p.trace (x,a.1) a.2) (n.run x).val ((z.run x).val,s)
end
end WM.Machine
