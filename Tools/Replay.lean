import Lean

/-!
Independently recheck the project with the Lean kernel. The fresh kernel
environment starts with external dependencies only. The low-level checked
API preserves the module part of private names. A single elaborator
environment for all modules would merge private matcher names.
-/
open Lean

abbrev Entries := Std.HashMap Name ConstantInfo

namespace Replay
structure State where
  checked : Kernel.Environment
  visited : NameSet := {}

abbrev Check := StateRefT State IO

def submit (d : Declaration) : Check Unit := do
  match (← get).checked.addDeclCore 0 d none with
  | .ok e => modify fun s => {s with checked := e}
  | .error e => throw <| IO.userError (← (e.toMessageData {}).toString)

def group (cs : Entries) (i : InductiveVal) : List InductiveType :=
  i.all.map fun n =>
    let info := cs[n]!.inductiveVal!
    let ctors := info.ctors.map fun k => { name := k, type := cs[k]!.type : Constructor }
    {name := n, type := info.type, ctors}

partial def visit (cs : Entries) (n : Name) : Check Unit := do
  if (← get).visited.contains n then return
  let some c := cs[n]? | return
  modify fun s => {s with visited := s.visited.insert n}
  match c with
  | .inductInfo i =>
    let block := group cs i
    for a in block do
      modify fun s => {s with visited := s.visited.insert a.name}
    for a in block do
      for k in a.type.getUsedConstants do visit cs k
      for ctor in a.ctors do
        for k in ctor.type.getUsedConstants do visit cs k
    submit (.inductDecl i.levelParams i.numParams block false)
  | .ctorInfo i => visit cs i.induct
  | .recInfo i => for k in i.all do visit cs k
  | _ =>
    for k in c.getUsedConstantsAsSet do visit cs k
    match c with
    | .defnInfo i => submit (.defnDecl i)
    | .thmInfo i => submit (.thmDecl i)
    | .opaqueInfo i => submit (.opaqueDecl i)
    | _ => throw <| IO.userError s!"Unexpected declaration {n}"

def verify (cs : Entries) : Check Unit := do
  for (n,_) in cs do visit cs n
  let env := (← get).checked
  for (n,c) in cs do
    let some d := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    unless c.type == d.type && c.value? true == d.value? true do
      throw <| IO.userError s!"Replayed declaration differs at {n}"
    -- The kernel generates these two kinds of declarations itself.
    match c,d with
    | .ctorInfo i, .ctorInfo j =>
      unless i == j do throw <| IO.userError s!"Constructor differs at {n}"
    | .recInfo i, .recInfo j =>
      unless i == j do throw <| IO.userError s!"Recursor differs at {n}"
    | .ctorInfo _, _ | .recInfo _, _ => throw <| IO.userError s!"Unexpected kind at {n}"
    | _,_ => pure ()
end Replay

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let core := args.contains "--core"
  let near := args.contains "--near"
  let binary := args.contains "--binary"
  let project := if binary then `BinaryNear else if near then `Near else if core then `WeightedMatching else `BitBound
  let localModule (n : Name) := (`WeightedMatching).isPrefixOf n || (`BitBound).isPrefixOf n ||
    (`Near).isPrefixOf n || (`BinaryNear).isPrefixOf n
  let target := if binary then `WM.weighted_bipartite_matching_strong
    else if near then `WM.weighted_bipartite_matching_near_linear
    else if core then `WM.weighted_bipartite_matching else `WM.weighted_bipartite_matching_full
  let env ← importModules #[{ module := project }] {}
  let (_, closure) := ((CollectAxioms.collect target).run env).run {}
  let mut deps := #[]
  let mut imports : NameSet := {}
  let mut names : Entries := {}
  let mut nmod := 0
  let mut count := 0
  let mut mods : Std.HashSet Name := {}
  let mut detail := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if localModule m then
      nmod := nmod + 1
      for i in data.imports do
        unless localModule i.module || imports.contains i.module do
          deps := deps.push i
          imports := imports.insert i.module
      for c in data.constants do
        let used := closure.visited.contains c.name
        if (`BitBound.Proof).isPrefixOf m || (`Near.Proof).isPrefixOf m then
          if used then throw <| IO.userError s!"Dependency on proof generator {c.name}"
          continue
        if c.isUnsafe || c.isPartial then
          if used then throw <| IO.userError s!"Nonlogical dependency {c.name}"
          continue
        if let .axiomInfo _ := c then throw <| IO.userError s!"Unexpected project axiom {c.name}"
        if c.getUsedConstantsAsSet.contains `sorryAx then
          throw <| IO.userError s!"Incomplete definition {c.name}"
        -- Imported modules sometimes generate the same equation lemma
        -- independently. Count it once and compare all copies.
        if let some previous := names[c.name]? then
          unless previous.type == c.type && previous.value? true == c.value? true do
            throw <| IO.userError s!"Conflicting declarations {c.name}"
          continue
        names := names.insert c.name c
        if used then
          mods := mods.insert m
          count := count + 1
        if args.contains "--dependencies" then
          detail := detail.push s!"{m}\t{c.name}\t{used}"
  if args.contains "--dependencies" then
    IO.FS.writeFile "dependencies.tsv" (String.intercalate "\n" detail.toList ++ "\n")
  IO.println s!"{nmod} project modules. The main proof reaches {count} declarations from {mods.size} modules."
  (← IO.getStdout).flush
  let base ← importModules deps {}
  for m in base.header.moduleNames do
    if localModule m then throw <| IO.userError s!"Project already imported in base: {m}"
  for (n,_) in names do
    if base.contains n then throw <| IO.userError s!"Name already present in dependencies {n}"
  let fresh := names
  unless fresh.contains target do throw <| IO.userError s!"Missing theorem {target}"
  IO.println s!"Rechecking {fresh.size} declarations with Lean.Kernel.Environment.addDeclCore"
  (← IO.getStdout).flush
  let (_, s) ← (Replay.verify fresh).run { checked := base.toKernelEnv }
  unless (s.checked.find? target).isSome do throw <| IO.userError "Main theorem missing after replay"
  for n in closure.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains n do
      throw <| IO.userError s!"Unexpected axiom {n}"
  IO.println s!"Kernel replay passed for {target}. Axioms {closure.axioms}"
