module

public import Solution
meta import Lean

/-! Inspect the visible declarations and all the proof terms, including private declarations. -/

#print axioms PlexExtrema.group_estimate
#print axioms PlexExtrema.group_obstruction
#print axioms PlexExtrema.sharp
#print axioms PlexExtrema.edit_bound
#print axioms PlexExtrema.edit_cost
#print axioms PlexExtrema.strict_loss
#print axioms PlexExtrema.half_stability
#print axioms PlexExtrema.forward_stability
#print axioms PlexExtrema.reverse_stability
#print axioms PlexExtrema.stability_iff
#print axioms PlexExtrema.binary_approximation
#print axioms PlexExtrema.admissible_maximizers
#print axioms PlexExtrema.maximum_all_orders
#print axioms PlexExtrema.maximum_limit
#print axioms PlexExtrema.rare_duplexes
#print axioms PlexExtrema.group_existence
#print axioms PlexExtrema.even_admissible
#print axioms PlexExtrema.odd_admissible
#print axioms PlexExtrema.available
#print axioms PlexExtrema.unavailable
#print axioms PlexExtrema.weighted_bound
#print axioms PlexExtrema.power_formula

open Lean Elab Command

set_option maxHeartbeats 60000000 in
run_cmd do
  let roots := #[
    ``PlexExtrema.group_estimate,
    ``PlexExtrema.group_obstruction,
    ``PlexExtrema.sharp,
    ``PlexExtrema.edit_bound,
    ``PlexExtrema.edit_cost,
    ``PlexExtrema.strict_loss,
    ``PlexExtrema.half_stability,
    ``PlexExtrema.forward_stability,
    ``PlexExtrema.reverse_stability,
    ``PlexExtrema.stability_iff,
    ``PlexExtrema.binary_approximation,
    ``PlexExtrema.admissible_maximizers,
    ``PlexExtrema.maximum_all_orders,
    ``PlexExtrema.maximum_limit,
    ``PlexExtrema.rare_duplexes,
    ``PlexExtrema.group_existence,
    ``PlexExtrema.even_admissible,
    ``PlexExtrema.odd_admissible,
    ``PlexExtrema.available,
    ``PlexExtrema.unavailable,
    ``PlexExtrema.weighted_bound,
    ``PlexExtrema.power_formula]
  let env ← getEnv
  let modules := env.header.moduleNames
  if modules.contains `Challenge then throwError "Challenge in proof imports"
  let expected := #[(`NearTransversals, 185), (`PerfectCovers, 167),
    (`SteinerMatchings, 96), (`ArrayPermanents, 160), (`LatinPlexes, 56),
    (`PlexMaximum, 58), (`Solution, 1)]
  for (root, count) in expected do
    let size := (modules.filter fun m => m.getRoot == root).size
    unless size == count do throwError "Unexpected module count for {root}: {size}"
  let project := modules.filter fun m => expected.any (fun e => e.1 == m.getRoot)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut entries := 0
  let mut proofs := 0
  let mut tagCount := 0
  let mut implCount := 0
  let tag := `NearTransversals.Kind.ctorIdx._impl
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
      if let some prev := constants[n]? then
        unless prev == ci do throwError "Conflicting declarations of {n}"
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
      if used.contains tag then throwError "Reference to the generated tag helper in {n}"
      -- Lean generates one low-level constructor tag reader for Kind.
      -- Check the implementation link, the argument type and the exact operation.
      if let some impl := Compiler.implementedByAttr.getParam? env n then
        unless m == `NearTransversals.RowKinds && n == `NearTransversals.Kind.ctorIdx &&
            impl == tag do throwError "Unexpected implementation of {n}"
        implCount := implCount + 1
      if ci.isUnsafe then
        unless m == `NearTransversals.RowKinds && n == tag do
          throwError "Unsafe declaration {n}"
        let some (.lam _ ty body _) := ci.value? | throwError "Unexpected tag function {n}"
        let .app (.app (.const op _) arg) (.bvar 0) := body | throwError "Unexpected tag body {n}"
        unless ty.isConstOf `NearTransversals.Kind && arg == ty &&
            (op == `getObjTagNat || op == `Lean.getObjTagNat) do
          throwError "Unexpected tag operation in {n}"
        tagCount := tagCount + 1
  unless tagCount == 1 && implCount == 1 do throwError "Unexpected generated tag function count"
  for t in roots do
    unless (constants[t]?).any (·.isTheorem) do throwError "Missing theorem {t}"
    let axs ← liftCoreM (collectAxioms t)
    unless axs.size == 3 do throwError "Unexpected number of axioms for {t}"
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {t}"
  logInfo m!"Checked {project.size} modules and {entries} declarations with {constants.size} distinct names."
  logInfo m!"Theorem entries: {proofs}. Checked the axioms of {roots.size} theorems."
  logInfo m!"The only unsafe declaration is the checked constructor tag operation."
