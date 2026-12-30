module

public import Solution
meta import Lean

/-!
# Proof checks

Report the axioms of the eleven exercises, the three specializations
to dimension three and the two analytic theorems. Read all project
declarations, including private bodies and recursor rules.
-/

open Lean Elab Command

#print axioms ArrayPermanents.stationary
#print axioms ArrayPermanents.two_cells
#print axioms ArrayPermanents.partial_three
#print axioms ArrayPermanents.partial_higher
#print axioms ArrayPermanents.partial_correction
#print axioms ArrayPermanents.near_diagonal
#print axioms ArrayPermanents.half_construction
#print axioms ArrayPermanents.maximum_limit
#print axioms ArrayPermanents.exact_reduction
#print axioms ArrayPermanents.integral_maximum
#print axioms ArrayPermanents.maximum_three
#print axioms ArrayPermanents.half_three
#print axioms ArrayPermanents.exact_three
#print axioms ArrayPermanents.stability_three
#print axioms ArrayPermanents.integrality_gap
#print axioms ArrayPermanents.explicit_gap

set_option maxHeartbeats 32000000 in
run_cmd do
  let roots := #[
    ``ArrayPermanents.stationary,
    ``ArrayPermanents.two_cells,
    ``ArrayPermanents.partial_three,
    ``ArrayPermanents.partial_higher,
    ``ArrayPermanents.partial_correction,
    ``ArrayPermanents.near_diagonal,
    ``ArrayPermanents.half_construction,
    ``ArrayPermanents.maximum_limit,
    ``ArrayPermanents.exact_reduction,
    ``ArrayPermanents.integral_maximum,
    ``ArrayPermanents.maximum_three,
    ``ArrayPermanents.half_three,
    ``ArrayPermanents.exact_three,
    ``ArrayPermanents.stability_three,
    ``ArrayPermanents.integrality_gap,
    ``ArrayPermanents.explicit_gap]
  let env ← getEnv
  let modules := env.header.moduleNames
  if modules.contains `Challenge then throwError "Challenge in proof imports"
  let expected := #[(`NearTransversals, 185), (`PerfectCovers, 167),
    (`SteinerMatchings, 96), (`ArrayPermanents, 160), (`Solution, 1)]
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
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {t}"
  logInfo m!"Checked {project.size} modules and {entries} declarations with {constants.size} distinct names."
  logInfo m!"Theorem entries: {proofs}. Checked the axioms of {roots.size} theorems."
  logInfo m!"The only unsafe declaration is the checked constructor tag operation."
