import BitBound.Proof.Terms

/-! Each named definition is proved once. The mutually shared
subprograms are visited from leaves to root, with calls on a decreasing
natural parameter discharged by the induction hypothesis. -/
open Lean Meta
namespace WM.Bits.Proof

private structure Order where
  used : Std.HashSet Nat := {}
  result : Array Nat := #[]
  deriving Inhabited

private partial def visit (g : Graph) (i : Nat) : StateM Order Unit := do
  if (← get).used.contains i then return
  modify fun s => {s with used := s.used.insert i}
  for j in g[i]!.args do visit g j
  if g[i]!.shared then
    modify fun s => {s with result := s.result.push i}

/-- A single proof-producing pass through a procedure, using the
already inferred grades of both its caller and its callees. -/
private partial def build (g : Graph) (s : Solver) (ih : Option Expr)
    (i : Nat) (x y : Label) : Make Expr := do
  let n := g[i]!
  if n.shared || n.op == "call" then
    let j := if n.shared then i else n.args[0]!
    let info := s.sites[j]!
    let pf ← if j == s.current then do
      let some h := ih | throwError "Recursive call outside induction at {i}"
      pure h
    else do
      let some h := (← get).facts[j]? | throwError "Dependency {j} needed at {i}"
      pure (if n.shared then h else mkApp h n.term.appArg!)
    return ← weaken n.term pf info.input info.result x y
  let k := (i,x.id)
  let some plan := s.localCache[k]? | throwError "No grade for node {i}"
  if let some e := (← get).localProofs[k]? then return ← weaken n.term e x plan.result x y
  let mut children := #[]
  for j in n.args, (u,v) in plan.calls do
    children := children.push (← build g s ih j u v)
  let e ← applyRule n plan children
  modify fun b => {b with localProofs := b.localProofs.insert k e}
  weaken n.term e x plan.result x y

private def procedure (g : Graph) (s : Solver) (name : Name) : Make Unit := do
  let i := s.current
  let n := g[i]!
  let info := s.sites[i]!
  let x := info.input
  let y := info.result
  modify fun b => {b with localProofs := {}}
  let statement ← claim n.term x y
  let base ← build g s none n.args[0]! x y
  let (type,value) ← if n.op == "family" then do
    let k := n.term.appArg!
    let motive ← mkLambdaFVars #[k] statement
    let step ← withLocalDeclD `ih statement fun h => do
      let pf ← build g s (some h) n.args[1]! x y
      mkLambdaFVars #[k,h] pf
    pure (← mkForallFVars #[k] statement,mkApp3 (mkConst ``Nat.rec [levelZero]) motive base step)
  else pure (statement,base)
  addDecl (.thmDecl {name,levelParams := [],type,value})
  modify fun b => {b with facts := b.facts.insert i (mkConst name)}

/-- Produce ordinary theorem declarations checked by the Lean kernel. -/
def derive (g : Graph) (root : Nat) (solver : Solver) (name : Name) : MetaM Unit := do
  let order := ((visit g root).run {}).2.result
  let mut solver := solver
  let mut book := ({} : Book)
  for i in order do
    let info := solver.sites[i]!
    let (out,s) := (infer g i info.input true).run {solver with current := i,localCache := {}}
    unless out.id == info.result.id do throwError "Unstable output at {i}"
    solver := s
    let thm := if i == root then name else name.appendAfter ("_sub" ++ toString i)
    try
      let (_,b) ← (procedure g s thm).run book
      book := b
    catch e =>
      throwError "While checking {i}, {g[i]!.term.getAppFn}: {e.toMessageData}"

end WM.Bits.Proof
