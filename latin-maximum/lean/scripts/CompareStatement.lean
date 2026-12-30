module

public import Solution
meta import Lean

/-!
# Compare the two interfaces after the build

Read the compiled exercise module as data, outside the proof environment.
Compare all universe parameters and types and the bodies of definitions.
The only declarations allowed to leave proofs open are the seven exercises.
-/

open Lean Elab Command

meta def readConstants (m : Name) : IO (Array ConstantInfo) := do
  let file ← findOLean m
  let parts ← readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"Missing data for {m}")
  return data.constants

set_option maxHeartbeats 8000000 in
run_cmd do
  let expected := #[
    `PerfectCovers.maximum_limit,
    `PerfectCovers.half_stability,
    `PerfectCovers.stability_iff,
    `PerfectCovers.admissible_maximizers,
    `PerfectCovers.edit_bound,
    `PerfectCovers.edit_cost_direct,
    `PerfectCovers.strict_loss_direct]
  let imports := (← getEnv).header.moduleNames
  if imports.contains `Challenge then throwError "Solution depends on Challenge"
  let challenge ← readConstants `Challenge
  let names : NameSet := challenge.foldl (fun s c => s.insert c.name) {}
  let mut solution : NameMap ConstantInfo := {}
  for m in imports do
    if [`NearTransversals, `PerfectCovers, `Solution].contains m.getRoot then
      for c in ← readConstants m do
        if names.contains c.name then solution := solution.insert c.name c
  let mut definitions : Nat := 0
  let mut certificates : Nat := 0
  let mut exercises : Array Name := #[]
  for c in challenge do
    let n := c.name
    let some s := solution.find? n | throwError "Missing declaration {n} in Solution"
    unless c.levelParams == s.levelParams && c.type == s.type do
      throwError "Different types for {n}"
    let hole := (c.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``sorryAx)
    match c, s with
    | .thmInfo _, .thmInfo _ =>
      if hole then
        exercises := exercises.push n
      else
        unless c.value? (allowOpaque := true) == s.value? (allowOpaque := true) do
          throwError "Different auxiliary proofs for {n}"
        certificates := certificates + 1
    | .defnInfo _, .defnInfo _ =>
      if hole then throwError "Incomplete definition {n}"
      unless c.value? (allowOpaque := true) == s.value? (allowOpaque := true) do
        throwError "Different values for {n}"
      definitions := definitions + 1
    | _, _ => throwError "Unexpected declaration kind for {n}"
  unless exercises.size == expected.size && expected.all exercises.contains do
    throwError "Unexpected list of exercises {exercises}"
  logInfo m!"All {definitions} definitions and {certificates} auxiliary proofs agree."
  logInfo m!"Identical statements for {exercises}."
