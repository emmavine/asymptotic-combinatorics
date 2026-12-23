module

public import RandomAssignment
public import Audit
meta import Lean

/-!
Final checks, run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`).
This file is not part of a library.
-/

open Lean Elab Command

/-! The statements with Mathlib only are theorems. -/

example : AssignmentStatement.UniformLimit := AssignmentStatement.uniformLimit

example : AssignmentStatement.ConjectureOne := AssignmentStatement.conjectureOne

example : AssignmentStatement.CompleteGraphFormula := AssignmentStatement.completeGraphFormula

example : AssignmentStatement.RingExample := AssignmentStatement.ringExample

/-! Axioms. -/

#print axioms AssignmentStatement.uniformLimit
#print axioms AssignmentStatement.conjectureOne
#print axioms AssignmentStatement.completeGraphFormula
#print axioms AssignmentStatement.ringExample
#print axioms AssignmentStatement.exists_isRegular
#print axioms AssignmentStatement.memLp_err
#print axioms RandomAssignment.theorem_one

/-! Every constant of every module of the repository: no axiom, no unsafe or opaque declaration, no `sorry`.
Moreover, the modules whose name is a prefix of the name of another module contain no constant at all. They only import other
modules, and `scripts/kernel_check.sh` leaves them out for this reason. -/

run_cmd do
  -- A separate environment with every private declaration and proof: a `module` file only sees the public part.
  let env ← importModules (#[`RandomAssignment, `Audit].map fun m => { module := m }) {}
  let mods := env.header.moduleNames
  let isProj (m : Name) := [`RandomAssignment, `Audit].contains m.getRoot
  let proj := mods.filter isProj
  let importOnly := proj.filter fun m => proj.any fun m' => m != m' && m.isPrefixOf m'
  let mut total := 0
  let mut bad : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := mods[i.toNat]!
    unless isProj m do continue
    total := total + 1
    if importOnly.contains m then bad := bad.push s!"{n} in the module {m}"
    if ci.isUnsafe && !n.isInternalDetail then bad := bad.push s!"unsafe {n}"
    if ci matches .axiomInfo _ then bad := bad.push s!"axiom {n}"
    if ci matches .opaqueInfo _ then bad := bad.push s!"opaque {n}"
    let used := ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true) |>.map
      (·.getUsedConstants) |>.getD #[])
    if used.contains ``sorryAx then bad := bad.push s!"sorry {n}"
  unless bad.isEmpty do throwError "suspicious declarations: {bad}"
  for t in [``AssignmentStatement.uniformLimit, ``AssignmentStatement.conjectureOne,
      ``AssignmentStatement.completeGraphFormula, ``AssignmentStatement.ringExample] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a} in {t}"
  logInfo m!"modules: {proj.size}, constants: {total}, suspicious declarations: none"
  logInfo m!"modules without constants: {importOnly}"
