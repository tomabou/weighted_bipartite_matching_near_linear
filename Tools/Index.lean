import Lean

/-!
Emit source locations and direct, local declaration references for the
two near-linear programs. This tool does not decide logical validity.
Use Tools/Replay.lean to check the proofs in a fresh kernel environment.
-/
open Lean

private def localModule (n : Name) : Bool :=
  (`WeightedMatching).isPrefixOf n || (`BitBound).isPrefixOf n ||
  (`Near).isPrefixOf n || (`BinaryNear).isPrefixOf n

private def kind : ConstantInfo → String
  | .thmInfo _ => "t"
  | .inductInfo _ => "i"
  | .ctorInfo _ => "c"
  | .recInfo _ => "r"
  | _ => "d"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `BinaryNear}, {module := `Near}] {}
  let mut names : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if localModule m then
      for c in data.constants do names := names.insert c.name
  let mut emitted : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if localModule m then
      for c in data.constants do
        if emitted.contains c.name then continue
        emitted := emitted.insert c.name
        let rr := declRangeExt.find? (level := .exported) env c.name <|>
          declRangeExt.find? (level := .server) env c.name
        let a := rr.map (fun r => r.range.pos.line) |>.getD 0
        let b := rr.map (fun r => r.range.endPos.line) |>.getD 0
        let mut refs := #[]
        for n in c.getUsedConstantsAsSet do
          if names.contains n && n != c.name then refs := refs.push n.toString
        IO.println (String.intercalate "\t" ([m.toString,c.name.toString,toString a,
          toString b,kind c] ++ refs.toList))
