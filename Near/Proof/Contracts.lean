import Near.Proof.Derive

/-!
Generate proofs for interfaces with recursive parameters. An interface
is a conjunction of ordinary Safe judgements. It is opened only at the
outermost level. The inferred labels and the imported induction hypotheses
are used to construct proof terms checked by the kernel.
-/
open Lean Meta
namespace WM.Bits.NearProof

private partial def expose (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isAppOf ``And || e.isAppOf ``Safe || e.isAppOf ``SafeM then return e
  let v ← whnfCore e
  if v != e then return ← expose v
  let some u ← unfoldDefinition? e true | throwError "Not a safety judgement: {e}"
  expose u

private structure UnitGoal where
  code : Expr
  src : Expr
  dst : Expr
  proof : Expr
  deriving Inhabited

private partial def separate (t : Expr) (pr : Expr := .bvar 0) :
    MetaM (Array UnitGoal) := do
  let u ← expose t
  if u.isAppOf ``And then
    let a := u.appFn!.appArg!
    let b := u.appArg!
    let l ← separate a (mkApp3 (mkConst ``And.left) a b pr)
    let r ← separate b (mkApp3 (mkConst ``And.right) a b pr)
    return l ++ r
  return #[⟨u.appFn!.appFn!.appArg!,u.appFn!.appArg!,u.appArg!,pr⟩]

private partial def combine (t : Expr) (ps : Array Expr) (i : Nat) : MetaM (Expr × Nat) := do
  let u ← expose t
  unless u.isAppOf ``And do return (ps[i]!,i+1)
  let a := u.appFn!.appArg!
  let b := u.appArg!
  let (l,j) ← combine a ps i
  let (r,j) ← combine b ps j
  return (mkApp4 (mkConst ``And.intro) a b l r,j)

private partial def grade (e : Expr) : MetaM (Flow Label) := do
  let e ← whnf e
  if e.isAppOf ``Grade.leaf then
    let some i ← getNatValue? e.appArg! | throwError "Not a natural literal: {e}"
    unless i ≤ 8 do throwError "Rank out of range: {i}"
    return pure (.atom i)
  if e.isAppOf ``Grade.fork then
    let l ← grade e.appFn!.appArg!
    let r ← grade e.appArg!
    return do pair (← l) (← r)
  throwError "Not a concrete grade: {e}"

private def readGoal (h : UnitGoal) : MetaM (Flow (Label × Label)) := do
  let a ← grade h.src
  let b ← grade h.dst
  return do return (← a,← b)

partial def Label.showTree : Label → String
  | .atom k => toString k
  | .fork _ a b => "(" ++ a.showTree ++ "," ++ b.showTree ++ ")"

partial def Label.le (a b : Label) : Bool :=
  if a.id == 0 || a.id == b.id then true
  else match a,b with
  | .atom i,.atom j => i ≤ j
  | .fork _ x y,.fork _ u v => x.le u && y.le v
  | _,_ => false

private def validate (g : Graph) (goals : Array Nat) (s : Solver)
    (target premise : Array (Label × Label)) (verbose : Bool) : MetaM Bool := do
  let mut ok := true
  for i in goals, (_,v) in target do
    let t := s.sites[i]!
    let good := t.result.le v
    if verbose || !good then
      logInfo m!"target {i} {g[i]!.term.getAppFn} {good}: {t.result.showTree} ≤ {v.showTree}"
    if !good then ok := false
  for (x,_) in premise, j in [:premise.size] do
    let got := s.actual.getD j Label.zero
    let good := got.le x
    if verbose || !good then
      logInfo m!"premise {j} {good}: {got.showTree} ≤ {x.showTree}"
    if !good then ok := false
  return ok

/-- The first parameters are compiler variables and abstract data instances.
The last numHyp parameters are the induction hypotheses. No hypothesis is
silently dropped from a generated theorem. -/
def generate (schema name : Name) (numHyp : Nat) (dry : Bool := false) : MetaM Unit := do
  let info ← getConstInfo schema
  let some val := info.value? | throwError "No schema definition for {schema}"
  forallTelescope val fun xs conclusion => do
    let mut premises := #[]
    let mut instances := #[]
    for x in xs, j in [:xs.size] do
      let t ← inferType x
      if t.isAppOf ``Data then
        instances := instances.push (t.appArg!,x)
      if j+numHyp ≥ xs.size then
        premises := premises ++ (← separate t x)
    let goals ← separate conclusion
    let wants ← goals.mapM readGoal
    let supplies ← premises.mapM readGoal
    let init : Book := { abstractTypes := instances, globals := xs,  givenProofs := premises.map (·.proof)}
    inspect (goals.map (·.code)) (premises.map (·.code)) fun g rs => do
      let run : Flow (Array (Label × Label) × Array (Label × Label)) := do
        let tg ← wants.mapM id
        let pr ← supplies.mapM id
        analyze g rs (tg.map Prod.fst) pr
        return (tg,pr)
      let ((tg,pr),s) := run.run {}
      logInfo m!"{schema}: {g.size} nodes, {s.sites.size} procedures, {s.rounds} inference steps"
      let good ← validate g rs s tg pr dry
      if dry then return
      unless good do throwError "Insufficient interface grades in {schema}"
      let proofs ← derive g rs s name init (tg.map Prod.snd)
      let (pf,_) ← combine conclusion proofs 0
      let value ← mkLambdaFVars xs pf
      addDecl (.thmDecl {name,levelParams:=[],type:=mkConst schema,value})

end WM.Bits.NearProof
