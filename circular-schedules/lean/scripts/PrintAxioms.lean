module

public import CircularSchedules.Main
public import CircularSchedules.ArticleForm
public import CircularSchedules.Tests
meta import Lean

/-!
Final checks, run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`).
This file is not part of a library.
-/

open Lean Elab Command

/-! The statements are theorems. -/

open CircularSchedules in
example : TheoremDegrees ∧ TheoremSpectrum ∧ TheoremCircle ∧ TheoremGrouping ∧ TheoremCount := main

/-! Axioms. -/

#print axioms CircularSchedules.main
#print axioms CircularSchedules.theoremDegrees
#print axioms CircularSchedules.theoremSpectrum
#print axioms CircularSchedules.theoremCircle
#print axioms CircularSchedules.theoremGrouping
#print axioms CircularSchedules.theoremCount
#print axioms CircularSchedules.ArticleForm.union_is_cycle
#print axioms CircularSchedules.ArticleForm.compat_adj
#print axioms CircularSchedules.ArticleForm.prob_unordered
#print axioms CircularSchedules.ArticleForm.compat_renumber
#print axioms CircularSchedules.ArticleForm.decomposition
#print axioms CircularSchedules.ArticleForm.theoremA_degrees
#print axioms CircularSchedules.ArticleForm.theoremA_spectrum
#print axioms CircularSchedules.ArticleForm.theoremB
#print axioms CircularSchedules.ArticleForm.theoremC
#print axioms CircularSchedules.circle4
#print axioms CircularSchedules.circle6
#print axioms CircularSchedules.grouped4
#print axioms CircularSchedules.grouped6
#print axioms CircularSchedules.count4

/-! Every constant of every module of the repository: no axiom, no unsafe or opaque declaration, no `sorry`.
Moreover, the modules whose name is a prefix of the name of another module contain no constant at all. They only import other
modules, and `scripts/kernel_check.sh` leaves them out for this reason. -/

run_cmd do
  -- A separate environment with every private declaration and proof: a `module` file only sees the public part.
  let env ← importModules (#[`CircularSchedules.Main, `CircularSchedules.ArticleForm, `CircularSchedules.Tests].map fun m => { module := m }) {}
  let mods := env.header.moduleNames
  let isProj (m : Name) := [`ArcMarginals, `CircularSchedules, `GrayCodes, `HamiltonDecompositions, `Jackson, `OneFactorizations, `Schedules, `Sequential, `TwoFactorizations].contains m.getRoot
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
  for t in [``CircularSchedules.main, ``CircularSchedules.theoremDegrees, ``CircularSchedules.theoremSpectrum, ``CircularSchedules.theoremCircle, ``CircularSchedules.theoremGrouping, ``CircularSchedules.theoremCount, ``CircularSchedules.ArticleForm.union_is_cycle, ``CircularSchedules.ArticleForm.compat_adj, ``CircularSchedules.ArticleForm.prob_unordered, ``CircularSchedules.ArticleForm.compat_renumber, ``CircularSchedules.ArticleForm.decomposition, ``CircularSchedules.ArticleForm.theoremA_degrees, ``CircularSchedules.ArticleForm.theoremA_spectrum, ``CircularSchedules.ArticleForm.theoremB, ``CircularSchedules.ArticleForm.theoremC, ``CircularSchedules.circle4, ``CircularSchedules.circle6, ``CircularSchedules.grouped4, ``CircularSchedules.grouped6, ``CircularSchedules.count4] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a} in {t}"
  logInfo m!"modules: {proj.size}, constants: {total}, suspicious declarations: none"
  logInfo m!"modules without constants: {importOnly}"
