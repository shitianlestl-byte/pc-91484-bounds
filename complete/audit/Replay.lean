import Lean
import Lean.Replay

/-! Kernel replay for PlummerSeven.olean. Run from the directory with
the freshly built file. The program does not import the proof module.
It loads the dependencies separately and replays the proof declarations. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData "PlummerSeven.olean"
  for imp in data.imports do
    unless imp.module == `Init || (`Mathlib).isPrefixOf imp.module do
      throw <| IO.userError s!"Unexpected direct dependency: {imp.module}"
  let base ← importModules data.imports {} 0
  let mut items : Std.HashMap Name ConstantInfo := {}
  let mut theorems : Nat := 0
  let mut excluded : NameSet := {}
  let mut excludedCount : Nat := 0
  for ci in data.constants do
    -- Only send kernel declarations. Leave compiler-only runtime
    -- artifacts out of the environment entirely, as in Lean.Replay.
    if ci.isUnsafe then
      excluded := excluded.insert ci.name
      excludedCount := excludedCount + 1
      continue
    if ci.isPartial then
      throw <| IO.userError s!"Partial declaration: {ci.name}"
    if ci.getUsedConstantsAsSet.contains `sorryAx then
      throw <| IO.userError s!"Unproved subgoal: {ci.name}"
    match ci with
    | .axiomInfo _ => throw <| IO.userError s!"New axiom: {ci.name}"
    | .thmInfo _ => theorems := theorems + 1
    | _ => pure ()
    if items.contains ci.name then
      throw <| IO.userError s!"Duplicate declaration: {ci.name}"
    items := items.insert ci.name ci
  for (name, ci) in items.toList do
    for dep in ci.getUsedConstantsAsSet do
      if excluded.contains dep then
        throw <| IO.userError s!"Unexpected runtime dependency of {name}: {dep}"
  IO.println s!"Excluded {excludedCount} compiler runtime entries. No proof declaration references them."
  IO.println s!"Replaying {items.size} safe declarations from the combined proof."
  let result ← base.replay items
  for (n, _) in items.toList do
    unless result.contains n do
      throw <| IO.userError s!"Missing declaration after replay: {n}"
  for n in [`Plummer.at_most_seven, `Plummer.example_exact, `Plummer.PC91484,
      `three_plummer_spheres] do
    unless !base.contains n && items.contains n do
      throw <| IO.userError s!"Expected a new theorem: {n}"
    match result.find? n with
    | some (.thmInfo _) => IO.println s!"Checked theorem {n}"
    | _ => throw <| IO.userError s!"Missing theorem: {n}"
  IO.println s!"Kernel replay passed. Theorem declarations including generated lemmas: {theorems}."
