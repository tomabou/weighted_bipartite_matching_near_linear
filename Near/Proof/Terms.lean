import Near.Proof.Infer
import BitBound.Fixed
import BitBound.StateLoops

/-! Translation to applications of the proved composition lemmas.
The only side-condition proof inserted below is reflexivity. In
particular, all comparisons of grades must hold by reduction. -/
open Lean Meta
namespace WM.Bits.NearProof

structure Book where
  types : Std.HashMap Expr Expr := {}
  abstractTypes : Array (Expr × Expr) := #[]
  globals : Array Expr := #[]
  givenProofs : Array Expr := #[]
  grades : Std.HashMap Nat Expr := {}
  localProofs : Std.HashMap Key Expr := {}
  facts : Std.HashMap Nat Expr := {}
  deriving Inhabited

abbrev Make := StateRefT Book MetaM

partial def reflectType (t : Expr) : Make Expr := do
  if let some d := (← get).types[t]? then return d
  let v ← whnf t
  if t.hasFVar then
    for (a,d) in (← get).abstractTypes do
      if a == t || a == v || (← isDefEq t a) then
        modify fun b => {b with types := b.types.insert t d}
        return d
  let binary (n : Name) := do
    let a := v.appFn!.appArg!
    let b := v.appArg!
    return mkApp4 (mkConst n) a b (← reflectType a) (← reflectType b)
  let unary (n : Name) (a : Expr) := do
    return mkApp2 (mkConst n) a (← reflectType a)
  let d ← match v.getAppFn.constName?.getD .anonymous with
  | `Nat => pure (mkConst ``index)
  | `Real => pure (mkConst ``scalar)
  | `Bool => pure (mkConst ``flag)
  | `Unit | `PUnit => pure (mkConst ``unit)
  | `Prod => binary ``prod
  | `Sum => binary ``sum
  | `Option => unary ``opt v.appArg!
  | `List => unary ``list v.appArg!
  | `WM.Machine.BinaryCell => unary ``tree v.appArg!
  | _ => do
    if !v.isForall then throwError "Unknown runtime type {v}"
    unary ``buffer v.bindingBody!
  modify fun b => {b with types := b.types.insert t d}
  return d

def reify (x : Label) : Make Expr := do
  if let some e := (← get).grades[x.id]? then return e
  let e ← match x with
  | .atom n => pure (mkApp (mkConst ``Grade.leaf) (mkNatLit n))
  | .fork _ a b => pure (mkApp2 (mkConst ``Grade.fork) (← reify a) (← reify b))
  modify fun b => {b with grades := b.grades.insert x.id e}
  return e

def signature (p : Expr) : Make (Bool × Array Expr) := do
  let ty ← whnf (← inferType p)
  let a := ty.getAppArgs
  match ty.getAppFn.constName?.getD .anonymous with
  | `WM.Machine.Code =>
    let (g,t,f) := (a[8]!,a[9]!,a[10]!)
    return (false,#[t,g,← reflectType g,← reflectType t,f,p])
  | `WM.Machine.Cmd =>
    let (s,g,t,f) := (a[8]!,a[9]!,a[10]!,a[11]!)
    return (true,#[t,g,s,← reflectType g,← reflectType t,← reflectType s,f,p])
  | _ => throwError "Expected a program, found {ty}"

def claim (p : Expr) (x y : Label) : Make Expr := do
  let (m,args) ← signature p
  let prop := mkConst (if m then ``SafeM else ``Safe)
  return mkAppN prop (args ++ #[← reify x,← reify y])

def reflTrue := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``Bool.true)

def weaken (p h : Expr) (a b c d : Label) : Make Expr := do
  if a.id == c.id && b.id == d.id then return h
  let (m,args) ← signature p
  let rule := mkConst (if m then ``SafeM.relax else ``Safe.relax)
  let grades ← #[a,b,c,d].mapM reify
  return mkAppN rule (grades ++ args ++ #[h,reflTrue,reflTrue])

private def checks : String → Nat
  | "@plus" | "@minus" | "@plusI" | "@minusI" | "@times" | "@mulI" | "@quotient"
  | "powI" | "powW" | "mscan" | "mloop" => 1
  | "@getD" | "@cons" | "mwrite" => 2
  | "@node" => 3
  | _ => 0

private def paramCount : String → Nat
  | "cast" | "branch" => 2
  | "caseSum" => 4
  | "mcaseSum" => 5
  | "mread" | "mwrite" | "nat" | "constant" => 1
  | "powI" | "powW" => 0
  | "mseq" | "mbind" | "mleft" | "mright" | "mcaseOpt" | "mloop" | "mscan" => 4
  | _ => 3

private def ruleArgs (n : Node) : Make (Name × Nat × Array Expr) := do
  let op := n.op
  if op.startsWith "@" then
    let a := (← whnf n.term.appArg!).getAppArgs
    let args := a.extract 8 a.size
    let k := if op == "@flag" || op == "@quotient" then args.size-1 else args.size
    return (.str `WM.Bits.Atom (op.drop 1),k,args)
  let a := n.term.getAppArgs
  let name := if op.startsWith "m" then .str `WM.Bits.State (op.drop 1)
              else .str `WM.Bits.Pure op
  let args := match op with
  | "cast" => #[a[0]!,a[1]!] ++ a.extract 10 a.size
  | "nat" | "constant" => #[a[1]!,a.back!]
  | "powI" | "powW" => #[a.back!]
  | _ => a.extract 8 a.size
  return (name,paramCount op,args)

def applyRule (n : Node) (plan : Plan) (children : Array Expr) : Make Expr := do
  let (lemmaName,k,args) ← ruleArgs n
  let data ← (args.extract 0 k).mapM reflectType
  let grades ← plan.params.mapM reify
  let side := Array.replicate (checks n.op) reflTrue
  return mkAppN (mkConst lemmaName) (args ++ data ++ grades ++ children ++ side)

end WM.Bits.NearProof
