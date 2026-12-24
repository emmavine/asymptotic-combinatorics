module

public import HamiltonDecompositions
meta import Lean

/-!
Final checks, run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`).
This file is not part of a library.
-/

open Lean Elab Command

/-! The statement is a theorem, and the small cases. -/

example : HamiltonDecompositions.MainTheorem := HamiltonDecompositions.mainTheorem

example : HamiltonDecompositions.numHamiltonDecompositions 1 = 1 := HamiltonDecompositions.num_one

example : HamiltonDecompositions.numHamiltonDecompositions 2 = 12 := HamiltonDecompositions.num_two

example : HamiltonDecompositions.numHamiltonDecompositions 3 = 5760 := HamiltonDecompositions.num_three

/-! Axioms. -/

#print axioms HamiltonDecompositions.mainTheorem
#print axioms HamiltonDecompositions.num_one
#print axioms HamiltonDecompositions.num_two
#print axioms HamiltonDecompositions.num_three

/-! Every constant of every module of the repository: no axiom, no unsafe or opaque declaration, no `sorry`.
Moreover, the modules whose name is a prefix of the name of another module contain no constant at all. They only import other
modules, and `scripts/kernel_check.sh` leaves them out for this reason. -/

run_cmd do
  -- A separate environment with every private declaration and proof: a `module` file only sees the public part.
  let env ← importModules (#[`HamiltonDecompositions].map fun m => { module := m }) {}
  let mods := env.header.moduleNames
  let isProj (m : Name) := [`OneFactorizations, `TwoFactorizations, `HamiltonDecompositions].contains m.getRoot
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
  for t in [``HamiltonDecompositions.mainTheorem, ``HamiltonDecompositions.num_one,
      ``HamiltonDecompositions.num_two, ``HamiltonDecompositions.num_three] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a} in {t}"
  logInfo m!"modules: {proj.size}, constants: {total}, suspicious declarations: none"
  logInfo m!"modules without constants: {importOnly}"
