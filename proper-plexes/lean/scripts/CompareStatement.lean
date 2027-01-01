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
  #[`ProperPlex.dense_plexes,
    `ProperPlex.proper_plexes,
    `ProperPlex.ordered_partitions,
    `ProperPlex.dense_rate,
    `ProperPlex.ordered_rate,
    `ProperPlex.cyclic_no_odd,
    `ProperPlex.latin_obstruction,
    `ProperPlex.steiner_obstruction,
    `ProperPlex.ordered_existence,
    `ProperPlex.dense_existence,
    `ProperPlex.odd_split,
    `ProperPlex.zero_sum_flows]

meta def definitions : Array Name :=
  #[`ProperPlex.Dense,
    `ProperPlex.DensePlexes,
    `ProperPlex.Estimate,
    `ProperPlex.IsLatin,
    `ProperPlex.IsSteiner,
    `ProperPlex.LatinObstruction,
    `ProperPlex.OrderedPartitions,
    `ProperPlex.PartConclusion,
    `ProperPlex.PartSizes,
    `ProperPlex.Partition,
    `ProperPlex.Plex,
    `ProperPlex.PlexConclusion,
    `ProperPlex.Pula,
    `ProperPlex.Rate.Bounds,
    `ProperPlex.Rate.DenseRate,
    `ProperPlex.Rate.Ordered,
    `ProperPlex.Rate.OrderedRate,
    `ProperPlex.Rate.Single,
    `ProperPlex.Square,
    `ProperPlex.SteinerObstruction,
    `ProperPlex.System,
    `ProperPlex.binaryEntropy,
    `ProperPlex.cyclic,
    `ProperPlex.degree,
    `ProperPlex.entropy,
    `ProperPlex.instDecidablePredFinsetPlex,
    `ProperPlex.instDecidablePredForallFinPartition,
    `ProperPlex.latin,
    `ProperPlex.latinOK,
    `ProperPlex.partitionCount,
    `ProperPlex.plexCount,
    `ProperPlex.steiner,
    `ProperPlex.steinerOK,
    `ProperPlex.FlowValue,
    `ProperPlex.IsFlow,
    `ProperPlex.instDecidablePredForallSubtypeFinsetFinMemSystemFlowValueIsFlow,
    `ProperPlex.flowCount,
    `ProperPlex.ZeroSumFlows]

meta def auxiliaries : Array Name :=
  #[`ProperPlex.DensePlexes._proof_1,
    `ProperPlex.PartSizes._proof_1,
    `ProperPlex.latin._proof_1,
    `ProperPlex.ZeroSumFlows._proof_1]

meta def readDeclarations (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"No declaration data in {m}")
  unless data.constNames.size == data.constants.size do
    throw (IO.userError s!"Inconsistent declaration data in {m}")
  return data.constNames.zip data.constants

-- The one-file specification shares the proof for the real numeral 2.
-- The two source modules each generate their own name for that proof.
-- Check the proofs themselves before accepting this change of name.
meta def numeral : Name := `ProperPlex.DensePlexes._proof_1
meta def otherNumeral : Name := `ProperPlex.Rate.DenseRate._proof_1

meta def alignNumeral (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n [] => if n == otherNumeral then some (mkConst numeral) else none
    | _ => none

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  unless mods.contains `Solution && !mods.contains `Challenge do
    throwError "Solution must be imported independently of Challenge"
  let expected := definitions ++ targets ++ auxiliaries
  let rows ← readDeclarations `Challenge
  let mut found : NameSet := {}
  let mut result : NameMap ConstantInfo := {}
  for mod in [`ProperPlex.Statement, `ProperPlex.Rate.Statement,
      `ProperPlex.Targets.Cyclic, `ProperPlex.Targets.Incidence,
      `ProperPlex.Main, `ProperPlex.Final.Existence,
      `ProperPlex.Flows.Statement, `ProperPlex.Flows.Conclusion] do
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
    else if auxiliaries.contains n then
      match ci, si with
      | .thmInfo a, .thmInfo b =>
        unless a.value == b.value && !a.value.getUsedConstants.contains ``sorryAx do
          throwError "Different auxiliary proof for {n}"
      | _, _ => throwError "Expected generated theorem for {n}"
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
        let rhs := if n == `ProperPlex.Rate.DenseRate then
            alignNumeral b.value else b.value
        unless a.value == rhs && a.safety == b.safety do
          throwError "Definitions differ for {n}"
      | _, _ => throwError "Expected two definitions for {n}"
  for n in expected do
    unless found.contains n do throwError "Missing Challenge declaration {n}"
  unless rows.size == 54 && definitions.size == 38 && targets.size == 12 &&
      auxiliaries.size == 4 do
    throwError "Unexpected number of statements or definitions"
  logInfo m!"All generated proofs agree in type and body."
  logInfo m!"Identical definitions: {definitions.size}. Identical theorem types: {targets.size}."
  for n in targets do logInfo m!"Checked {n}"

end StatementComparison
