module

public import BoundedDegree
meta import Lean

/-!
Final checks, run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`).
This file is not part of a library.
-/

open Lean Elab Command

/-! The statements are theorems; small values of `R(d)`. -/

example : MixedDegree.TheoremMain := MixedDegree.theoremMain

example : BoundedDegree.TheoremA := BoundedDegree.theoremA

example : BoundedDegree.TheoremB := BoundedDegree.theoremB

example : MixedDegree.CorollaryCMain := MixedDegree.corollaryC_main

example : MixedDegree.CorollaryCMainSharp := MixedDegree.corollaryC_main_sharp

example : BoundedDegree.CorollaryDMean := BoundedDegree.corollaryDMean

example : BoundedDegree.CorollaryDCount := BoundedDegree.corollaryDCount

example : BoundedDegree.numFact 5 ![2, 2] = 12 := BoundedDegree.numFact_22

/-! Axioms. -/

#print axioms MixedDegree.theoremMain
#print axioms BoundedDegree.theoremA
#print axioms BoundedDegree.theoremB
#print axioms MixedDegree.corollaryC_main
#print axioms MixedDegree.corollaryC_main_sharp
#print axioms BoundedDegree.corollaryDMean
#print axioms BoundedDegree.corollaryDCount
#print axioms BoundedDegree.numFact_111
#print axioms BoundedDegree.numFact_12
#print axioms BoundedDegree.numFact_22
#print axioms BoundedDegree.numFact_4

/-! Every constant of every module of the repository: no axiom, no unsafe or opaque declaration, no `sorry`.
Moreover, the modules whose name is a prefix of the name of another module contain no constant at all. They only import other
modules, and `scripts/kernel_check.sh` leaves them out for this reason. -/

run_cmd do
  -- A separate environment with every private declaration and proof: a `module` file only sees the public part.
  let env ← importModules (#[`BoundedDegree].map fun m => { module := m }) {}
  let mods := env.header.moduleNames
  let isProj (m : Name) := [`OneFactorizations, `BoundedDegree, `MixedDegree].contains m.getRoot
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
  for t in [``MixedDegree.theoremMain, ``BoundedDegree.theoremA, ``BoundedDegree.theoremB, ``MixedDegree.corollaryC_main, ``MixedDegree.corollaryC_main_sharp, ``BoundedDegree.corollaryDMean, ``BoundedDegree.corollaryDCount, ``BoundedDegree.numFact_111, ``BoundedDegree.numFact_12, ``BoundedDegree.numFact_22, ``BoundedDegree.numFact_4] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a} in {t}"
  logInfo m!"modules: {proj.size}, constants: {total}, suspicious declarations: none"
  logInfo m!"modules without constants: {importOnly}"
