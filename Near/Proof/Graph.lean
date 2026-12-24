import Lean

/-!
# Building proof terms for the concrete pseudocode

This is an elaboration tool only. The generated terms are applications of
the lemmas in the other modules. Ill-typed certificates are rejected by
the kernel independently of this tool. No Boolean test from this file
is assumed by a theorem.

We retain sharing of subprograms. In the fixed-type families the natural recursion
is a compiler parameter. The subprogram has a fixed input and output
type. We handle each family by one proof by ordinary natural induction.
-/
open Lean Meta
namespace WM.Bits.NearProof

def families : Array Name := #[
  `WM.Gate.P.check, `WM.Tower.P.beginAll, `WM.Tower.P.deleteAll, `WM.Route.Repair.P.review,
  `WM.Route.Game.P.strategy, `WM.Pricing.P.low, `WM.Pricing.P.static,
  `WM.Sizing.P.lowLoss, `WM.Sizing.P.lossAt, `WM.Ruler.P.lossAt, `WM.Sizing.P.degree]

structure Node where
  term : Expr
  op : String
  args : Array Nat := #[]
  givenId : Nat := 0
  deriving Inhabited

def Node.shared (n : Node) := n.op == "named" || n.op == "family"

abbrev Graph := Array Node

private structure Builder where
  cache : Std.HashMap Expr Nat := {}
  nodes : Graph := #[]
  external : Array Expr := #[]

private abbrev Build := StateT Builder MetaM

private def add (key : Expr) (e : Expr) (op : String) (args : Array Nat := #[]) (ext : Nat := 0) : Build Nat := do
  let i := (← get).nodes.size
  modify fun s => {s with cache := s.cache.insert key i, nodes := s.nodes.push ⟨e,op,args,ext⟩}
  return i

private def localIndex (vs : Array Expr) (e : Expr) :=
  e.hasFVar && vs.any (fun v => e.containsFVar v.fvarId!)

private def share (vs : Array Expr) (n : Name) (e : Expr) :=
  !(localIndex vs e) && (`WM).isPrefixOf n && !(`WM.Machine).isPrefixOf n &&
    !(`WM.Wire).isPrefixOf n && !(`WM.Trie).isPrefixOf n

private def arity : String → Option Nat
  | "read" | "write" | "nat" | "constant" | "powI" | "powW" => some 0
  | "inl" | "inr" | "pure" | "left" | "right" => some 1
  | "pair" | "seq" | "bind" => some 2
  | "scan" | "loop" | "caseSum" | "caseOpt" | "branch" => some 3
  | _ => none

private partial def collect (vars : Array Expr) (e : Expr) : Build Nat := do
  let e := e.consumeMData
  if let some i := (← get).cache[e]? then return i
  let n := e.getAppFn.constName?.getD .anonymous
  if e.hasFVar then
    let ext := (← get).external
    for p in ext, k in [:ext.size] do
      if p.getAppFn.constName? == some n then
        if ← isDefEq p e then return ← add e e "given" #[] k
  if let some j := families.idxOf? n then
    let key := e.appFn!
    let i ← match (← get).cache[key]? with
    | some i => pure i
    | none => do
      if localIndex vars key then throwError "Dependent compiler parameter in {n}"
      let i ← add key (mkApp key vars[j]!) "family"
      let base ← unfoldDefinition (mkApp key (mkNatLit 0))
      let step ← unfoldDefinition (mkApp key (mkNatSucc vars[j]!))
      let children := #[← collect vars base, ← collect vars step]
      modify fun s => {s with nodes := s.nodes.modify i ({· with args := children})}
      pure i
    return ← add e e "call" #[i]
  if n.getPrefix == `WM.Machine.Code || n.getPrefix == `WM.Machine.Cmd then
    let m := if n.getPrefix == `WM.Machine.Cmd then "m" else ""
    let stem := n.getString!
    if stem == "atom" then
      let op ← whnf e.appArg!
      let some tag := op.getAppFn.constName? | throwError "Unresolved primitive {op}"
      return ← add e e ("@"++tag.getString!)
    if stem == "castFun" || stem == "changeFun" then
      return ← add e e (m++"cast") #[← collect vars e.appFn!.appArg!]
    if let some k := arity stem then
      let args := e.getAppArgs
      let children ← (args.extract (args.size-k) args.size).mapM (collect vars)
      return ← add e e (m++stem) children
  let a ← whnfCore e
  let some b ← (if a == e then unfoldDefinition? e true else pure (some a))
    | throwError "Unable to expose the pseudocode of {e}"
  let child ← collect vars b
  if share vars n e then return ← add e e "named" #[child]
  modify fun s => {s with cache := s.cache.insert e child}
  return child

/-- Build several goal graphs in the same sharing table. Each outer
wrapper records one independent call with a prescribed input grade. -/
def inspect {α : Type} [Inhabited α] (goals external : Array Expr)
    (k : Graph → Array Nat → MetaM α) : MetaM α := do
  let decls := families.map fun n => (n.appendAfter "_index", fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls fun vars => do
    let collectAll : Build (Array Nat) := do
      let mut rs := #[]
      for p in goals do
        let c ← collect vars p
        let j := (← get).nodes.size
        modify fun s => {s with nodes := s.nodes.push {term := p,op := "named",args := #[c]}}
        rs := rs.push j
      return rs
    let (roots,b) ← collectAll.run {external}
    k b.nodes roots

end WM.Bits.NearProof
