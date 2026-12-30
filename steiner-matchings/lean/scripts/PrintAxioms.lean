module

public import Solution
meta import Lean

/-!
# Proof checks

List the axioms for the three statements and eleven related results. Inspect
all declarations in the proof libraries, including private bodies.
-/

open Lean Elab Command

#print axioms SteinerMatchings.three_free
#print axioms SteinerMatchings.two_free
#print axioms SteinerMatchings.large_matching
#print axioms SteinerMatchings.Local.estimates
#print axioms SteinerMatchings.Saturation.saturation
#print axioms SteinerMatchings.phase_gap
#print axioms SteinerMatchings.Design.extraction
#print axioms SteinerMatchings.Exposure.mixed
#print axioms SteinerMatchings.Diagonal.asymptotic
#print axioms SteinerMatchings.Reading.word_bound
#print axioms SteinerMatchings.Scalar.parameters
#print axioms SteinerMatchings.Series.convergence
#print axioms SteinerMatchings.Sectors.broad
#print axioms SteinerMatchings.Sectors.boundary

set_option maxHeartbeats 16000000 in
run_cmd do
  let roots := #[
    ``SteinerMatchings.three_free,
    ``SteinerMatchings.two_free,
    ``SteinerMatchings.large_matching,
    ``SteinerMatchings.Local.estimates,
    ``SteinerMatchings.Saturation.saturation,
    ``SteinerMatchings.phase_gap,
    ``SteinerMatchings.Design.extraction,
    ``SteinerMatchings.Exposure.mixed,
    ``SteinerMatchings.Diagonal.asymptotic,
    ``SteinerMatchings.Reading.word_bound,
    ``SteinerMatchings.Scalar.parameters,
    ``SteinerMatchings.Series.convergence,
    ``SteinerMatchings.Sectors.broad,
    ``SteinerMatchings.Sectors.boundary]
  let env ← getEnv
  let modules := env.header.moduleNames
  if modules.contains `Challenge then throwError "Challenge in proof imports"
  let project := modules.filter fun m =>
    [`SteinerMatchings, `NearTransversals, `Solution].contains m.getRoot
  unless project.size == 272 && project.contains `Solution do
    throwError "Unexpected project module count {project.size}"
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut entries := 0
  let logical := `SteinerMatchings.Diagonal.bound
  let runtime := `SteinerMatchings.Diagonal.bound._unsafe_rec
  let mut runtimeCount := 0
  let mut logicalCount := 0
  let mut tagCount := 0
  for m in project do
    let file ← findOLean m
    let parts ← readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
    let some (data, _) := parts.back? | throwError "Missing module data for {m}"
    unless data.isModule do throwError "Unexpected file format for {m}"
    for ci in data.constants do
      let n := ci.name
      entries := entries + 1
      if let some prev := constants[n]? then
        unless prev.type == ci.type && prev.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
          throwError "Conflicting declarations of {n}"
      constants := constants.insert n ci
      if ci matches .axiomInfo _ then throwError "Axiom {n}"
      if ci matches .opaqueInfo _ then throwError "Opaque declaration {n}"
      let used := ci.getUsedConstantsAsSet
      -- The kernel definition of bound uses structural recursion on natural
      -- numbers. Lean also emits a recursive helper for execution. No other
      -- declaration in the project may refer to that helper, even in a type.
      if n != runtime && used.contains runtime then
        throwError "Reference to the compiler helper in {n}"
      if n == logical then
        unless m == `SteinerMatchings.Diagonal.Reduction && !ci.isPartial && !ci.isUnsafe &&
            used.contains `Nat.brecOn && used.contains `SteinerMatchings.Diagonal.bound._f do
          throwError "Expected structural recursion for {n}"
        logicalCount := logicalCount + 1
      if ci.isPartial then
        unless m == `SteinerMatchings.Diagonal.Reduction && n == runtime do
          throwError "Partial declaration {n}"
        let some defn := env.find? logical | throwError "Missing structural definition"
        unless ci.type == defn.type && ci.levelParams == defn.levelParams do
          throwError "Unexpected type for {n}"
        let some (.lam _ _ (.lam _ _ (.lam _ _ body _) _) _) := ci.value? |
          throwError "Unexpected compiler helper {n}"
        unless body.isAppOfArity `SteinerMatchings.Diagonal.bound.match_1 4 &&
            body.getAppArgs[1]! == mkBVar 0 do
          throwError "Unexpected recursion argument in {n}"
        let .lam _ _ base _ := body.getAppArgs[2]! | throwError "Missing base case"
        let .lam _ _ step _ := body.getAppArgs[3]! | throwError "Missing successor case"
        unless !base.getUsedConstants.contains runtime &&
            base.getUsedConstants.contains `SteinerMatchings.Diagonal.losses &&
            step.isAppOfArity `HAdd.hAdd 6 &&
            step.getAppArgs[4]! == mkApp3 (mkConst runtime) (mkBVar 3) (mkBVar 2) (mkBVar 0) do
          throwError "Unexpected recursive step in {n}"
        for dep in used do
          if [`SteinerMatchings, `NearTransversals].contains dep.getRoot &&
              !([runtime, `SteinerMatchings.Diagonal.bound.match_1,
                `SteinerMatchings.Diagonal.losses].contains dep) then
            throwError "Unexpected project dependency {dep} in {n}"
        runtimeCount := runtimeCount + 1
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
      if used.contains ``sorryAx then throwError "Unfinished declaration {n}"
  unless runtimeCount == 1 && logicalCount == 1 do
    throwError "Missing compiler helper or structural definition"
  unless tagCount == 1 do throwError "Unexpected number of generated tag functions {tagCount}"
  for t in roots do
    unless (constants[t]?).any (·.isTheorem) do throwError "Missing theorem {t}"
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {t}"
  logInfo m!"Checked {project.size} modules and {entries} declarations with {constants.size} distinct names."
  logInfo m!"Checked the axioms of {roots.size} theorems."
  logInfo m!"The only unsafe declaration is the checked constructor tag operation."
  logInfo m!"The structural bound is checked. No other declaration refers to its runtime helper."
