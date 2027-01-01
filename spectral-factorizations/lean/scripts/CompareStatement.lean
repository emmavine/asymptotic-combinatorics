module

public import Solution
meta import Lean

/-!
# Comparing the statements

The two modules deliberately use the same declaration names. Read the
compiled challenge separately so that it cannot supply a declaration to
the solution. Inspect the private data too, including the defining terms.
-/

open Lean Elab Command

namespace StatementComparison

meta def targets : Array Name :=
  #[`SpectralFactors.eigen_existence,
    `SpectralFactors.eigen_counting,
    `SpectralFactors.boundary_existence,
    `SpectralFactors.boundary_counting,
    `SpectralFactors.existence,
    `SpectralFactors.counting]

meta def definitions : Array Name :=
  #[`SpectralFactors.Edges,
    `SpectralFactors.Simple,
    `SpectralFactors.starAt,
    `SpectralFactors.deg,
    `SpectralFactors.Regular,
    `SpectralFactors.cut,
    `SpectralFactors.Expands,
    `SpectralFactors.Factorization,
    `SpectralFactors.nbr,
    `SpectralFactors.UpperGap,
    `SpectralFactors.col,
    `SpectralFactors.CountBound,
    `SpectralFactors.Existence,
    `SpectralFactors.Counting,
    `SpectralFactors.BoundaryCounting,
    `SpectralFactors.BoundaryExistence,
    `SpectralFactors.adjacency,
    `SpectralFactors.SecondGap,
    `SpectralFactors.EigenExistence,
    `SpectralFactors.EigenCounting]

meta def readDeclarations (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"No declaration data in {m}")
  unless data.constNames.size == data.constants.size do
    throw (IO.userError s!"Inconsistent declaration data in {m}")
  return data.constNames.zip data.constants

-- The real numeral 2 uses a generated proof of AtLeastTwo (1 + 1).
-- The first definition using this numeral in a file supplies its name.
-- Only this proof may be shared differently across the two file layouts.
meta def numeral : Name := `SpectralFactors.CountBound._proof_1
meta def otherNumeral : Name := `SpectralFactors.SpectralStep._proof_1

meta def alignNumeral (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n [] => if n == otherNumeral then some (mkConst numeral) else none
    | _ => none

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  unless mods.contains `Solution && !mods.contains `Challenge do
    throwError "Solution must be imported independently of Challenge"
  let expected := (definitions ++ targets).push numeral
  let rows ← readDeclarations `Challenge
  let mut found : NameSet := {}
  let mut result : NameMap ConstantInfo := {}
  for mod in [`SpectralFactors.Statement, `SpectralFactors.Skeleton,
      `SpectralFactors.Spectrum.Data, `SpectralFactors.Main] do
    unless mods.contains mod do throwError "Unreachable statement module {mod}"
    for (n, ci) in ← readDeclarations mod do
      if expected.contains n || n == otherNumeral then
        if result.contains n then throwError "Duplicate solution entry {n}"
        result := result.insert n ci
  for (n, ci) in rows do
    unless expected.contains n do throwError "Unexpected Challenge declaration {n}"
    if found.contains n then throwError "Repeated declaration {n}"
    found := found.insert n
    let some si := result.find? n | throwError "Missing Solution declaration {n}"
    unless ci.levelParams == si.levelParams && ci.type == si.type do
      throwError "Types differ for {n}"
    if n == numeral then
      let some other := result.find? otherNumeral | throwError "Missing second numeral proof"
      match ci, si, other with
      | .thmInfo a, .thmInfo b, .thmInfo c =>
        unless a.levelParams.isEmpty && c.levelParams.isEmpty &&
            a.type == c.type && a.value == b.value && a.value == c.value &&
            !a.value.getUsedConstants.contains ``sorryAx do
          throwError "The auxiliary proofs of the numeral constraint differ"
      | _, _, _ => throwError "Expected proofs of the numeral constraint"
    else if targets.contains n then
      match ci, si with
      | .thmInfo a, .thmInfo b =>
        unless a.value.getUsedConstants.contains ``sorryAx do
          throwError "Expected a statement placeholder for {n}"
        if b.value.getUsedConstants.contains ``sorryAx then
          throwError "Missing proof for {n}"
      | _, _ => throwError "Expected two theorems for {n}"
    else
      match ci, si with
      | .defnInfo a, .defnInfo b =>
        let rhs := if n == `SpectralFactors.BoundaryExistence then
            alignNumeral b.value else b.value
        unless a.value == rhs && a.safety == b.safety do
          throwError "Definitions differ for {n}"
      | _, _ => throwError "Expected two definitions for {n}"
  for n in expected do
    unless found.contains n do throwError "Missing Challenge declaration {n}"
  unless rows.size == 27 && definitions.size == 20 && targets.size == 6 do
    throwError "Unexpected number of statements or definitions"
  logInfo m!"Both generated numeral proofs agree in type and body."
  logInfo m!"Identical definitions: {definitions.size}. Identical theorem types: {targets.size}."
  for n in targets do logInfo m!"Checked {n}"

end StatementComparison
