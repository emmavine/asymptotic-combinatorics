module

public import ArcMarginals
public import Jackson
meta import Lean

/-!
Final checks, run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`).
This file is not part of a library.
-/

open Lean Elab Command

/-! The statements with Mathlib only are theorems. -/

example : CompatibleTours.UndirectedTheorem := Jackson.undirectedTheorem

example : CompatibleTours.DirectedTheorem := Jackson.directedTheorem

example : CompatibleTours.UndirectedOnline := Jackson.undirectedOnline

example : CompatibleTours.DirectedOnline := Jackson.directedOnline

/-! Axioms. -/

#print axioms Jackson.undirectedTheorem
#print axioms Jackson.directedTheorem
#print axioms Jackson.undirectedOnline
#print axioms Jackson.directedOnline
#print axioms CompatibleTours.Tests.transition_injective
#print axioms CompatibleTours.Tests.even_degree
#print axioms CompatibleTours.Tests.upper_bound
#print axioms CompatibleTours.Tests.compatible_iff_edges
#print axioms CompatibleTours.Tests.triangle_not_online
#print axioms CompatibleTours.Tests.complete_tours
#print axioms CompatibleTours.Tests.loops_diTours
#print axioms Realization.realization

/-! Every constant of every module of the repository: no axiom, no unsafe or opaque declaration, no `sorry`.
No theorem mentions `JacksonConjecture`, which is an open statement.
Moreover, the modules whose name is a prefix of the name of another module contain no constant at all. They only import other
modules, and `scripts/kernel_check.sh` leaves them out for this reason. -/

run_cmd do
  -- A separate environment with every private declaration and proof: a `module` file only sees the public part.
  let env ← importModules (#[`ArcMarginals, `Jackson].map fun m => { module := m }) {}
  let mods := env.header.moduleNames
  let isProj (m : Name) := [`ArcMarginals, `Jackson].contains m.getRoot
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
    if used.contains ``CompatibleTours.JacksonConjecture then bad := bad.push s!"{n} uses the open conjecture"
  unless bad.isEmpty do throwError "suspicious declarations: {bad}"
  for t in [``Jackson.undirectedTheorem, ``Jackson.directedTheorem, ``Jackson.undirectedOnline, ``Jackson.directedOnline,
      ``CompatibleTours.Tests.transition_injective, ``CompatibleTours.Tests.even_degree, ``CompatibleTours.Tests.upper_bound,
      ``CompatibleTours.Tests.compatible_iff_edges, ``CompatibleTours.Tests.triangle_not_online,
      ``CompatibleTours.Tests.complete_tours, ``CompatibleTours.Tests.loops_diTours, ``Realization.realization] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a} in {t}"
  logInfo m!"modules: {proj.size}, constants: {total}, suspicious declarations: none"
  logInfo m!"modules without constants: {importOnly}"
