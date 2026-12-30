module

public import Solution
meta import Lean

/-!
# Proof checks

List the axioms for the seven statements and twenty related results. Inspect
all declarations in the proof libraries, including private bodies.
-/

open Lean Elab Command

#print axioms PerfectCovers.maximum_limit
#print axioms PerfectCovers.maximum_all_orders
#print axioms PerfectCovers.maximum_admissible_orders
#print axioms PerfectCovers.half_stability
#print axioms PerfectCovers.stable_tables
#print axioms PerfectCovers.stability_iff
#print axioms PerfectCovers.admissible_maximizers
#print axioms PerfectCovers.strict_loss_direct
#print axioms PerfectCovers.edit_cost_direct
#print axioms PerfectCovers.edit_bound
#print axioms PerfectCovers.Groups.exact_deletion
#print axioms PerfectCovers.admissible_rate
#print axioms PerfectCovers.latin_sharp_direct
#print axioms PerfectCovers.no_admissible_two_mod_four
#print axioms PerfectCovers.binary_approximation
#print axioms PerfectCovers.half_lower
#print axioms PerfectCovers.full_formula
#print axioms PerfectCovers.full_local
#print axioms PerfectCovers.fine_separation
#print axioms PerfectCovers.latin_hole_bounds
#print axioms PerfectCovers.prescribed_cells
#print axioms PerfectCovers.through_top
#print axioms PerfectCovers.upper_bound
#print axioms PerfectCovers.Half.rounding
#print axioms PerfectCovers.Half.reconstruction
#print axioms PerfectCovers.Half.local_law
#print axioms PerfectCovers.defect_rigidity

set_option maxHeartbeats 16000000 in
run_cmd do
  let roots := #[
    ``PerfectCovers.maximum_limit,
    ``PerfectCovers.maximum_all_orders,
    ``PerfectCovers.maximum_admissible_orders,
    ``PerfectCovers.half_stability,
    ``PerfectCovers.stable_tables,
    ``PerfectCovers.stability_iff,
    ``PerfectCovers.admissible_maximizers,
    ``PerfectCovers.strict_loss_direct,
    ``PerfectCovers.edit_cost_direct,
    ``PerfectCovers.edit_bound,
    ``PerfectCovers.Groups.exact_deletion,
    ``PerfectCovers.admissible_rate,
    ``PerfectCovers.latin_sharp_direct,
    ``PerfectCovers.no_admissible_two_mod_four,
    ``PerfectCovers.binary_approximation,
    ``PerfectCovers.half_lower,
    ``PerfectCovers.full_formula,
    ``PerfectCovers.full_local,
    ``PerfectCovers.fine_separation,
    ``PerfectCovers.latin_hole_bounds,
    ``PerfectCovers.prescribed_cells,
    ``PerfectCovers.through_top,
    ``PerfectCovers.upper_bound,
    ``PerfectCovers.Half.rounding,
    ``PerfectCovers.Half.reconstruction,
    ``PerfectCovers.Half.local_law,
    ``PerfectCovers.defect_rigidity]
  let env ← getEnv
  let modules := env.header.moduleNames
  if modules.contains `Challenge then throwError "Challenge in proof imports"
  let project := modules.filter fun m =>
    [`PerfectCovers, `NearTransversals, `Solution].contains m.getRoot
  unless project.size == 353 && project.contains `Solution do
    throwError "Unexpected project module count {project.size}"
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut tagCount := 0
  for m in project do
    let file ← findOLean m
    let parts ← readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
    let some (data, _) := parts.back? | throwError "Missing module data for {m}"
    unless data.isModule do throwError "Unexpected file format for {m}"
    for ci in data.constants do
      let n := ci.name
      if let some prev := constants[n]? then
        unless prev.type == ci.type && prev.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
          throwError "Conflicting declarations of {n}"
      constants := constants.insert n ci
      if ci matches .axiomInfo _ then throwError "Axiom {n}"
      if ci matches .opaqueInfo _ then throwError "Opaque declaration {n}"
      if ci.isPartial then throwError "Partial declaration {n}"
      if isExtern env n then throwError "External implementation of {n}"
      -- Lean generates a constructor tag operation for this inductive type.
      -- Permit only that operation and verify the body of its runtime helper.
      if let some impl := Compiler.implementedByAttr.getParam? env n then
        unless m == `NearTransversals.RowKinds && n == `NearTransversals.Kind.ctorIdx &&
            impl == `NearTransversals.Kind.ctorIdx._impl do
          throwError "Unexpected implementation of {n}"
      if ci.isUnsafe then
        unless m == `NearTransversals.RowKinds && n == `NearTransversals.Kind.ctorIdx._impl do
          throwError "Unsafe declaration {n}"
        let some (.lam _ ty body _) := ci.value? | throwError "Unexpected tag function {n}"
        let .app (.app (.const op _) arg) (.bvar 0) := body | throwError "Unexpected tag body {n}"
        unless ty.isConstOf `NearTransversals.Kind && arg == ty &&
            (op == `getObjTagNat || op == `Lean.getObjTagNat) do
          throwError "Unexpected tag operation in {n}"
        tagCount := tagCount + 1
      let used := ci.type.getUsedConstants ++
        (ci.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[])
      if used.contains ``sorryAx then throwError "Unfinished declaration {n}"
  unless tagCount == 1 do throwError "Unexpected number of generated tag functions {tagCount}"
  for t in roots do
    unless (constants[t]?).any (·.isTheorem) do throwError "Missing theorem {t}"
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {t}"
  logInfo m!"Checked {project.size} modules, {constants.size} distinct constants and {roots.size} theorems."
  logInfo m!"The only unsafe declaration is the checked constructor tag operation."
