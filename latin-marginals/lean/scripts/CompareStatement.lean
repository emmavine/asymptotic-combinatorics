module

meta import Lean

/-!
Compares `Challenge.lean` and `Solution.lean`, after the build (`lake env lean scripts/CompareStatement.lean`).
Every declaration of `Challenge` must exist, with the same type and, unless it is a theorem, with the same value, in one of
the modules of the project imported by `Solution`. The compiled files are read directly, proofs and private declarations
included. This file is not part of a library.
-/

open Lean Elab Command

/-- Imports and constants of a module, with values and proofs. -/
meta def readModule (m : Name) : IO (Array Name × Array ConstantInfo) := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
  let some (data, _) := parts.back? | throw (IO.userError s!"no data for {m}")
  return (data.imports.map (·.module), data.constants)

run_cmd do
  -- the modules of the project imported by `Solution`
  let mut proved : Std.HashMap Name ConstantInfo := {}
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[`Solution]
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    let (imports, constants) ← readModule m
    for c in constants do proved := proved.insert c.name c
    for i in imports do
      if i.getRoot == `Marginals then todo := todo.push i
      else unless [`Mathlib, `Init].contains i do throwError "{m} imports {i}"
  if seen.contains `Challenge then throwError "Solution imports Challenge"
  let (imports, constants) ← readModule `Challenge
  unless imports.all [`Mathlib, `Init].contains do throwError "Challenge imports {imports}"
  let mut defs : Nat := 0
  let mut thms : Array Name := #[]
  for c in constants do
    let n := c.name
    let some s := proved[n]? | throwError "{n} is missing in Solution"
    unless c.levelParams == s.levelParams && c.type == s.type do throwError "{n}: different types"
    match c, s with
    | .thmInfo c, .thmInfo s =>
      if s.value.getUsedConstants.contains ``sorryAx then throwError "{n} is not proved"
      if c.value.getUsedConstants.contains ``sorryAx then thms := thms.push n else defs := defs + 1
    | _, _ =>
      unless c.value? (allowOpaque := true) == s.value? (allowOpaque := true) do throwError "{n}: different values"
      defs := defs + 1
  let expected := #[`Marginals.Full.mainTheorem, `Marginals.Full.latin_marginals_interior, `Marginals.Full.powerTheorem,
    `Marginals.Full.boundedTheorem, `Marginals.Factor.factorMainTheorem, `Marginals.Factor.factorization_marginals_interior,
    `Marginals.latin_marginals, `Marginals.latin_marginals_radius,
    `Marginals.factorization_marginals, `Marginals.factorization_marginals_radius]
  unless thms.size == expected.size && expected.all thms.contains do throwError "unexpected list of theorems: {thms}"
  logInfo m!"{defs} definitions and other declarations agree; same statements for {thms}"
