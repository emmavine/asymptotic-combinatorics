module

public import Solution
meta import Lean

/-!
# Compare the exercise and the proof library

Run after building `Challenge` and `Solution`. Read the compiled declarations
directly so that a second copy of the Mathlib environment is unnecessary.
For each declaration in the exercise, compare its level parameters and type.
For definitions compare the values as well.
-/

open Lean Elab Command

meta def declarations (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"no data for {m}")
  return data.constNames.zip data.constants

set_option maxHeartbeats 4000000 in
run_cmd do
  let expected := #[`NearTransversals.theorem_one, `NearTransversals.near_existence,
    `NearTransversals.weighted_all_sizes, `NearTransversals.weighted_refined]
  let imports := (← getEnv).header.moduleNames
  if imports.contains `Challenge then throwError "Solution imports Challenge"
  let challenge ← declarations `Challenge
  let names : NameSet := challenge.foldl (fun s (n, _) => s.insert n) {}
  let mut solution : NameMap ConstantInfo := {}
  for m in imports do
    if m.getRoot == `NearTransversals || m == `Solution then
      for (n, c) in ← declarations m do
        if names.contains n then solution := solution.insert n c
  let mut defs : Nat := 0
  let mut thms : Array Name := #[]
  for (n, c) in challenge do
    let some s := solution.find? n | throwError "{n} is missing in Solution"
    unless c.levelParams == s.levelParams && c.type == s.type do
      throwError "{n} has different types"
    match c, s with
    | .thmInfo _, .thmInfo _ =>
      if (c.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``sorryAx) then
        thms := thms.push n
    | _, _ =>
      unless c.value? (allowOpaque := true) == s.value? (allowOpaque := true) do
        throwError "{n} has different values"
      defs := defs + 1
  unless thms.size == expected.size && expected.all thms.contains do
    throwError "unexpected list of exercises {thms}"
  logInfo m!"{defs} definitions and other declarations agree. Identical statements for {thms}."
