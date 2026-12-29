module

public import Solution
meta import Lean

/-!
# Check the proof library

Print the axioms of each conclusion. Inspect compiled declarations, including
private proof bodies, for gaps and unexpected axioms or implementations.
-/

open Lean Elab Command

#print axioms NearTransversals.theorem_one
#print axioms NearTransversals.near_existence
#print axioms NearTransversals.weighted_all_sizes
#print axioms NearTransversals.weighted_refined

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let proj := env.header.moduleNames.filter fun m => m.getRoot == `NearTransversals || m == `Solution
  unless proj.size == 186 do
    throwError "expected 185 library modules and Solution, found {proj.size} modules"
  let mut total := 0
  let mut bad : Array String := #[]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  for m in proj do
    let f ← findOLean m
    let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
    let some (data, _) := parts.back? | throwError "no data for {m}"
    for (n, ci) in data.constNames.zip data.constants do
      total := total + 1
      if let some prev := seen[n]? then
        unless prev.type == ci.type && prev.value? true == ci.value? true do
          bad := bad.push s!"conflicting declarations {n}"
      seen := seen.insert n ci
      if ci.isPartial then bad := bad.push s!"partial declaration {n}"
      if ci matches .axiomInfo _ then bad := bad.push s!"axiom {n}"
      if ci matches .opaqueInfo _ then bad := bad.push s!"opaque declaration {n}"
      if isExtern env n then bad := bad.push s!"external implementation {n}"
      if let some fn := Compiler.implementedByAttr.getParam? env n then
        unless n == `NearTransversals.Kind.ctorIdx && fn == `NearTransversals.Kind.ctorIdx._impl do
          bad := bad.push s!"unexpected implementation {n} via {fn}"
      if ci.isUnsafe then
        -- Lean generates this implementation of the constructor index of Kind.
        unless m == `NearTransversals.RowKinds && n == `NearTransversals.Kind.ctorIdx._impl do
          throwError "unexpected unsafe declaration {n}"
        let some (.lam _ ty body _) := ci.value? | throwError "unexpected generated function"
        let .app (.app (.const op _) arg) (.bvar 0) := body | throwError "unexpected generated body"
        unless ty.isConstOf `NearTransversals.Kind && arg == ty &&
            (op == `getObjTagNat || op == `Lean.getObjTagNat) do
          throwError "unexpected constructor index implementation {op}"
      let used := ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true) |>.map
        (·.getUsedConstants) |>.getD #[])
      if used.contains ``sorryAx then bad := bad.push s!"unproved declaration {n}"
  unless bad.isEmpty do throwError "suspicious declarations {bad}"
  for t in [``NearTransversals.theorem_one, ``NearTransversals.near_existence,
      ``NearTransversals.weighted_all_sizes, ``NearTransversals.weighted_refined] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom {a} in {t}"
  logInfo m!"{proj.size} modules, {total} entries, {seen.size} distinct constants. No suspicious declarations."
