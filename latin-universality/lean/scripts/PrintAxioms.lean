module

public import Solution
meta import Lean

/-! Inspect the visible declarations and all the proof terms, including private declarations. -/

#print axioms LatinBlocks.latin_bound
#print axioms LatinBlocks.equal_blocks
#print axioms LatinBlocks.degenerate
#print axioms LatinBlocks.positive_definite
#print axioms LatinBlocks.lattice_local
#print axioms LatinBlocks.comparison
#print axioms LatinBlocks.same_lattice
#print axioms LatinBlocks.variation
#print axioms LatinBlocks.mean_free
#print axioms LatinBlocks.covariance_delta
#print axioms LatinBlocks.simple_bound
#print axioms LatinBlocks.balanced
#print axioms LatinBlocks.latin_balanced
#print axioms LatinBlocks.halves
#print axioms LatinBlocks.enumeration
#print axioms LatinBlocks.number_eq
#print axioms LatinBlocks.det_axis
#print axioms LatinBlocks.assignments_card
#print axioms LatinBlocks.triples_card
#print axioms LatinBlocks.balanced_card
#print axioms LatinBlocks.simple_exists
#print axioms LatinBlocks.witnesses
#print axioms LatinBlocks.obstruction
#print axioms LatinBlocks.families
#print axioms LatinBlocks.orthogonal
#print axioms LatinBlocks.encodings
#print axioms LatinBlocks.orthogonal_array
#print axioms LatinBlocks.steiner
#print axioms LatinBlocks.one_factorization
#print axioms LatinBlocks.plane_section
#print axioms LatinBlocks.residue_boxes
#print axioms LatinBlocks.joint_threshold
#print axioms LatinBlocks.residue_profile
#print axioms LatinBlocks.residue_transition
#print axioms LatinBlocks.residue_threshold

open Lean Elab Command

set_option maxHeartbeats 60000000 in
run_cmd do
  let roots := #[
    ``LatinBlocks.latin_bound,
    ``LatinBlocks.equal_blocks,
    ``LatinBlocks.degenerate,
    ``LatinBlocks.positive_definite,
    ``LatinBlocks.lattice_local,
    ``LatinBlocks.comparison,
    ``LatinBlocks.same_lattice,
    ``LatinBlocks.variation,
    ``LatinBlocks.mean_free,
    ``LatinBlocks.covariance_delta,
    ``LatinBlocks.simple_bound,
    ``LatinBlocks.balanced,
    ``LatinBlocks.latin_balanced,
    ``LatinBlocks.halves,
    ``LatinBlocks.enumeration,
    ``LatinBlocks.number_eq,
    ``LatinBlocks.det_axis,
    ``LatinBlocks.assignments_card,
    ``LatinBlocks.triples_card,
    ``LatinBlocks.balanced_card,
    ``LatinBlocks.simple_exists,
    ``LatinBlocks.witnesses,
    ``LatinBlocks.obstruction,
    ``LatinBlocks.families,
    ``LatinBlocks.orthogonal,
    ``LatinBlocks.encodings,
    ``LatinBlocks.orthogonal_array,
    ``LatinBlocks.steiner,
    ``LatinBlocks.one_factorization,
    ``LatinBlocks.plane_section,
    ``LatinBlocks.residue_boxes,
    ``LatinBlocks.joint_threshold,
    ``LatinBlocks.residue_profile,
    ``LatinBlocks.residue_transition,
    ``LatinBlocks.residue_threshold]
  let env ← getEnv
  let modules := env.header.moduleNames
  if modules.contains `Challenge then throwError "Challenge in proof imports"
  let expected := #[(`BlockLaws, 217), (`Solution, 1)]
  for (root, count) in expected do
    let size := (modules.filter fun m => m.getRoot == root).size
    unless size == count do throwError "Unexpected module count for {root}: {size}"
  let project := modules.filter fun m => expected.any (fun e => e.1 == m.getRoot)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut entries := 0
  let mut proofs := 0
  let mut copies := 0
  let mut changed := 0
  let mut union : Std.HashSet Name := {}
  for m in project do
    let file ← findOLean m
    let parts ← readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
    let some (data, _) := parts.back? | throwError "Missing module data for {m}"
    unless data.isModule do throwError "Unexpected file format for {m}"
    unless data.constNames.size == data.constants.size do throwError "Missing names {m}"
    for ci in data.constants do
      let n := ci.name
      entries := entries + 1
      if ci.isTheorem then proofs := proofs + 1
      -- Separate modules can request the same generated equation theorem.
      -- Check its type and inspect every copy, including both proof terms.
      if let some prev := constants[n]? then
        copies := copies + 1
        let .str _ suffix := n | throwError "Unexpected duplicate {n}"
        unless n.getRoot == `BlockLaws && prev.isTheorem && ci.isTheorem &&
            ["eq_1", "eq_2", "congr_simp", "else_eq"].contains suffix &&
            prev.type == ci.type && prev.levelParams == ci.levelParams do
          throwError "Conflicting declarations of {n}"
        unless prev == ci do
          logInfo m!"Different proofs of {n} with identical type, including {m}."
          changed := changed + 1
      constants := constants.insert n ci
      if ci matches .axiomInfo _ then throwError "Axiom {n}"
      if ci matches .opaqueInfo _ then throwError "Opaque declaration {n}"
      if ci.isPartial then throwError "Partial declaration {n}"
      if isExtern env n then throwError "External implementation of {n}"
      let mut used := ci.getUsedConstantsAsSet
      if let .recInfo info := ci then
        for rule in info.rules do
          used := (used.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
      if used.contains ``sorryAx then throwError "Unfinished declaration {n}"
      if ci.isUnsafe then throwError "Unsafe declaration {n}"
      if (Compiler.implementedByAttr.getParam? env n).isSome then
        throwError "Unexpected implementation of {n}"
      for target in used do union := union.insert target
  logInfo m!"Repeated entries {copies}, different proof terms {changed}, dependencies {union.size}"
  -- Every local term has been scanned from the private data. For each
  -- reference outside this closure, inspect Lean's imported axiom set.
  let kernel := env.toKernelEnv
  let mut external : Nat := 0
  for n in union do
    if constants.contains n then continue
    unless (kernel.find? n).isSome do throwError "Missing external reference {n}"
    let used ← liftCoreM (collectAxioms n)
    for a in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in external reference {n}"
    external := external + 1
  logInfo m!"Checked the dependencies of {external} external references."
  for t in roots do
    unless (constants[t]?).any (·.isTheorem) do throwError "Missing theorem {t}"
    let axs ← liftCoreM (collectAxioms t)
    unless axs.size == 3 do throwError "Unexpected number of axioms for {t}"
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {t}"
  logInfo m!"Checked {project.size} modules and {entries} declarations with {constants.size} distinct names."
  logInfo m!"Theorem entries: {proofs}. Checked the axioms of {roots.size} theorems."
