module

public import Solution
meta import Lean

/-!
Compares `Challenge.lean` and `Solution.lean`, after the build (`lake env lean scripts/CompareStatement.lean`).
Every declaration of `Challenge`, except private lemmas, must exist in a module imported by `Solution`, with the same type and, unless it is a theorem, with the same value.
The compiled files are read directly, because two environments which contain Mathlib need much memory. This file is not part of a library.
-/

open Lean Elab Command

/-- All the declarations of a compiled module, with the private ones and the proofs. -/
meta def declarations (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"no data for {m}")
  return data.constNames.zip data.constants

run_cmd do
  let challenge ← declarations `Challenge
  let names : NameSet := challenge.foldl (fun s (n, _) => s.insert n) {}
  let mut solution : NameMap ConstantInfo := {}
  for m in (← getEnv).header.moduleNames do
    if [`Decomp, `ArcMarginals, `Solution].contains m.getRoot then
      for (n, c) in ← declarations m do
        if names.contains n then solution := solution.insert n c
  let mut defs : Nat := 0
  let mut thms : Array Name := #[]
  for (n, c) in challenge do
    -- steps of the proofs of other theorems (symmetry of the graphs); a definition which used them would differ below
    if isPrivateName n && c matches .thmInfo _ then continue
    let some s := solution.find? n | throwError "{n} is missing in Solution"
    unless c.levelParams == s.levelParams && c.type == s.type do throwError "{n}: different types"
    match c, s with
    | .thmInfo _, .thmInfo _ =>
      if (c.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``sorryAx) then thms := thms.push n
    | _, _ =>
      unless c.value? (allowOpaque := true) == s.value? (allowOpaque := true) do throwError "{n}: different values"
      defs := defs + 1
  let expected := #[`Decomp.Meaning.hasExactDecomposition_iff, `Decomp.Meaning.numDec_eq_partitions, `Decomp.oddGraphTheorem_unconditional,
    `Decomp.middleLevelsTheorem_unconditional, `Decomp.Count.oddGraphCounting, `Decomp.Count.middleLevelsCounting,
    `Decomp.johnsonTheorem_unconditional, `Decomp.CountLarge.johnsonCounting_all, `Decomp.Pattern.criterion]
  unless thms.size == expected.size && expected.all thms.contains do throwError "unexpected list of theorems: {thms}"
  logInfo m!"{defs} definitions and other declarations agree; same statements for {thms}"
