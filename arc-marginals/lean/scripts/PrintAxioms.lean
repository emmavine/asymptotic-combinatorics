module

public import ArcMarginals
public import Audit
meta import Lean

/-!
Final checks, run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`).
This file is not part of a library.
-/

open Lean Elab Command

/-! The statements with Mathlib only are theorems. -/

example : Statement.Theorem := Statement.theorem_holds

example : Statement.CountingTheorem := Statement.countingTheorem

example : Statement.HypercubeCorollary := Statement.hypercubeCorollary_holds

example : Statement.CubeLowerBound := Statement.cubeLowerBound

example : Statement.ProductCriterion := Statement.productCriterion

example : Statement.DirectedProductCriterion := Statement.directedProductCriterion

example : Statement.BlockTheorem := Statement.blockTheorem_holds
example : Statement.DirectTheorem := Statement.directTheorem_holds

example : Statement.H 2 = 1 := Statement.H_two

example : Statement.H 3 = 6 := Statement.H_three

/-! Axioms. -/

#print axioms Statement.theorem_holds
#print axioms Statement.countingTheorem
#print axioms Statement.hypercubeCorollary_holds
#print axioms Statement.cubeLowerBound
#print axioms Statement.productCriterion
#print axioms Statement.directedProductCriterion
#print axioms Statement.blockTheorem_holds
#print axioms Statement.admissible_cube
#print axioms Statement.H_two
#print axioms Statement.H_three
#print axioms Realization.realization
#print axioms Applications.Counting.cube_hamiltonian_cycles
#print axioms Applications.Products.product_hamiltonian_iff
#print axioms Applications.Products.product_isHamiltonian_iff
#print axioms Blocks.block_theorem
#print axioms Blocks.one_block
#print axioms Blocks.glued
#print axioms Blocks.nonvacuous
#print axioms Statement.directTheorem_holds
#print axioms Blocks.Direct.direct_theorem
#print axioms Blocks.Direct.free_transition
#print axioms Blocks.Direct.nonvacuous_direct

/-! Every constant of every module of the repository: no axiom, no unsafe or opaque declaration, no `sorry`.
Moreover, the modules whose name is a prefix of the name of another module contain no constant at all. They only import other
modules, and `scripts/kernel_check.sh` leaves them out for this reason. -/

run_cmd do
  -- A separate environment with every private declaration and proof: a `module` file only sees the public part.
  let env ← importModules (#[`ArcMarginals, `Audit].map fun m => { module := m }) {}
  let mods := env.header.moduleNames
  let isProj (m : Name) := [`ArcMarginals, `Audit].contains m.getRoot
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
  for t in [``Statement.theorem_holds,
      ``Statement.countingTheorem,
      ``Statement.hypercubeCorollary_holds,
      ``Statement.cubeLowerBound,
      ``Statement.productCriterion,
      ``Statement.directedProductCriterion,
      ``Statement.blockTheorem_holds,
      ``Blocks.block_theorem,
      ``Blocks.one_block,
      ``Blocks.glued,
      ``Blocks.nonvacuous,
      ``Statement.directTheorem_holds,
      ``Blocks.Direct.direct_theorem,
      ``Blocks.Direct.free_transition,
      ``Blocks.Direct.nonvacuous_direct,
      ``Statement.admissible_cube,
      ``Statement.H_two,
      ``Statement.H_three,
      ``Realization.realization,
      ``Applications.Counting.cube_hamiltonian_cycles,
      ``Applications.Products.product_hamiltonian_iff,
      ``Applications.Products.product_isHamiltonian_iff] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a} in {t}"
  logInfo m!"modules: {proj.size}, constants: {total}, suspicious declarations: none"
  logInfo m!"modules without constants: {importOnly}"
