module

public import Solution
meta import Lean

/-!
# Compare the two interfaces after the build

Read the compiled exercise module as data, outside the proof environment.
Compare all types and universe parameters. For definitions, auxiliary
proofs, the inductive predicate, its constructor and its recursor, compare
the complete declaration data, including the reduction rules. Only the
eleven exercises may use a placeholder.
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
    `ArrayPermanents.integrality_gap,
    `ArrayPermanents.explicit_gap,
    `ArrayPermanents.stability_three,
    `ArrayPermanents.maximum_limit,
    `ArrayPermanents.half_construction,
    `ArrayPermanents.exact_reduction,
    `ArrayPermanents.integral_maximum,
    `ArrayPermanents.partial_three,
    `ArrayPermanents.partial_higher,
    `ArrayPermanents.partial_correction,
    `ArrayPermanents.near_diagonal]
  let imports := (← getEnv).header.moduleNames
  if imports.contains `Challenge then throwError "Solution depends on Challenge"
  let challenge ← readConstants `Challenge
  let names : NameSet := challenge.foldl (fun s c => s.insert c.name) {}
  let mut solution : NameMap ConstantInfo := {}
  for m in imports do
    if [`NearTransversals, `PerfectCovers, `SteinerMatchings, `ArrayPermanents, `Solution].contains m.getRoot then
      for c in ← readConstants m do
        if names.contains c.name then
          if let some prev := solution.find? c.name then
            unless prev == c do throwError "Conflicting proof declarations for {c.name}"
          solution := solution.insert c.name c
  let mut definitions : Nat := 0
  let mut certificates : Nat := 0
  let mut structural : Nat := 0
  let mut exercises : Array Name := #[]
  for c in challenge do
    let n := c.name
    let some s := solution.find? n | throwError "Missing declaration {n} in Solution"
    unless c.levelParams == s.levelParams && c.type == s.type do
      throwError "Different types for {n}"
    let hole := c.getUsedConstantsAsSet.contains ``sorryAx
    match c, s with
    | .thmInfo _, .thmInfo _ =>
      if hole then
        exercises := exercises.push n
      else
        unless c == s do throwError "Different auxiliary proofs for {n}"
        certificates := certificates + 1
    | .defnInfo _, .defnInfo _ =>
      if hole then throwError "Incomplete definition {n}"
      unless c == s do throwError "Different definitions for {n}"
      definitions := definitions + 1
    | .inductInfo _, .inductInfo _
    | .ctorInfo _, .ctorInfo _
    | .recInfo _, .recInfo _ =>
      if hole then throwError "Incomplete structural declaration {n}"
      unless c == s do throwError "Different structural declarations for {n}"
      structural := structural + 1
    | _, _ => throwError "Unexpected declaration kind for {n}"
  unless exercises.size == expected.size && expected.all exercises.contains do
    throwError "Unexpected list of exercises {exercises}"
  unless structural == 3 do throwError "Unexpected structural declaration count {structural}"
  logInfo m!"Identical definitions: {definitions}. Identical auxiliary proofs: {certificates}."
  logInfo m!"Identical inductive, constructor and recursor declarations: {structural}."
  logInfo m!"Identical statements for {exercises}."
