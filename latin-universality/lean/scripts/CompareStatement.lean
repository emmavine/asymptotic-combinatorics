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
  #[`LatinBlocks.latin_bound,
    `LatinBlocks.equal_blocks,
    `LatinBlocks.degenerate,
    `LatinBlocks.positive_definite,
    `LatinBlocks.lattice_local,
    `LatinBlocks.comparison,
    `LatinBlocks.same_lattice,
    `LatinBlocks.variation,
    `LatinBlocks.mean_free,
    `LatinBlocks.covariance_delta,
    `LatinBlocks.simple_bound,
    `LatinBlocks.balanced,
    `LatinBlocks.latin_balanced,
    `LatinBlocks.halves,
    `LatinBlocks.enumeration,
    `LatinBlocks.number_eq,
    `LatinBlocks.det_axis,
    `LatinBlocks.assignments_card,
    `LatinBlocks.triples_card,
    `LatinBlocks.balanced_card,
    `LatinBlocks.simple_exists,
    `LatinBlocks.witnesses,
    `LatinBlocks.obstruction,
    `LatinBlocks.families,
    `LatinBlocks.orthogonal,
    `LatinBlocks.encodings,
    `LatinBlocks.orthogonal_array,
    `LatinBlocks.steiner,
    `LatinBlocks.one_factorization,
    `LatinBlocks.plane_section,
    `LatinBlocks.residue_boxes,
    `LatinBlocks.joint_threshold,
    `LatinBlocks.residue_profile,
    `LatinBlocks.residue_transition,
    `LatinBlocks.residue_threshold]

meta def readDeclarations (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"No declaration data in {m}")
  unless data.constNames.size == data.constants.size do
    throw (IO.userError s!"Inconsistent declaration data in {m}")
  return data.constNames.zip data.constants

set_option maxHeartbeats 3200000 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  unless mods.contains `Solution && !mods.contains `Challenge do
    throwError "Solution must be imported independently of Challenge"
  let specs ← readDeclarations `Challenge
  let mut result : NameMap ConstantInfo := {}
  for (n, ci) in ← readDeclarations `Solution do
    if result.contains n then throwError "Duplicate solution entry {n}"
    result := result.insert n ci
  let mut found : NameSet := {}
  let mut defs := 0
  let mut aux := 0
  for (n, ci) in specs do
    if found.contains n then throwError "Repeated declaration {n}"
    found := found.insert n
    let some si := result.find? n | throwError "Missing Solution declaration {n}"
    unless ci.levelParams == si.levelParams && ci.type == si.type do
      throwError "Types differ for {n}"
    if targets.contains n then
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
        unless a.value == b.value && a.safety == b.safety do
          throwError "Definitions differ for {n}"
        defs := defs + 1
      | .thmInfo a, .thmInfo b =>
        unless a.value == b.value && !a.value.getUsedConstants.contains ``sorryAx do
          throwError "Auxiliary proofs differ for {n}"
        aux := aux + 1
      | _, _ => throwError "Unexpected declaration for {n}"
  for n in targets do
    unless found.contains n do throwError "Missing theorem {n}"
  logInfo m!"Identical definitions: {defs}. Identical theorem types: {targets.size}."
  logInfo m!"Identical auxiliary proofs: {aux}."
  unless specs.size == defs + aux + targets.size && targets.size == 35 && defs == 117 && aux == 6 do
    throwError "Unexpected number of statements or definitions"
  for n in targets do logInfo m!"Checked {n}"

end StatementComparison
