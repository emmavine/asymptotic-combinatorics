module

public import Discrepancy
public import DiscrepancyKN
public import Spectre.Theorem
public import SpectreKN.Main
meta import Lean

/-!
Final checks, run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`).
This file is not part of a library.
-/

open Lean Elab Command

/-! The statements are theorems. -/

example : Discrepancy.TheoremDiscrepancy := Discrepancy.theorem_discrepancy

example : Discrepancy.TheoremEmptyBoxes := Discrepancy.theorem_emptyBoxes

example : Discrepancy.TheoremExistence := Discrepancy.theorem_existence

example : Spectre.TheoremTrilinear := Spectre.theoremTrilinear

example : Spectre.TheoremSections := Spectre.theoremSections

example : DiscrepancyKN.TheoremDiscrepancy := DiscrepancyKN.theorem_discrepancy

example : DiscrepancyKN.TheoremEmptyBoxes := DiscrepancyKN.theorem_emptyBoxes

example : DiscrepancyKN.TheoremExistence := DiscrepancyKN.theorem_existence

example : SpectreKN.TheoremTrilinear := SpectreKN.trilinear

example : SpectreKN.TheoremSections := SpectreKN.sections

/-! Axioms. -/

#print axioms Discrepancy.theorem_discrepancy
#print axioms Discrepancy.theorem_emptyBoxes
#print axioms Discrepancy.theorem_existence
#print axioms Spectre.theoremTrilinear
#print axioms Spectre.theoremSections
#print axioms DiscrepancyKN.theorem_discrepancy
#print axioms DiscrepancyKN.theorem_emptyBoxes
#print axioms DiscrepancyKN.theorem_existence
#print axioms SpectreKN.trilinear
#print axioms SpectreKN.sections

/-! Every constant of every module of the repository: no axiom, no unsafe or opaque declaration, no `sorry`.
Moreover, the modules whose name is a prefix of the name of another module contain no constant at all. They only import other
modules, and `scripts/kernel_check.sh` leaves them out for this reason. -/

run_cmd do
  -- A separate environment with every private declaration and proof: a `module` file only sees the public part.
  let env ← importModules (#[`Discrepancy, `DiscrepancyKN, `Spectre.Theorem, `SpectreKN.Main].map fun m => { module := m }) {}
  let mods := env.header.moduleNames
  let isProj (m : Name) := [`Discrepancy, `DiscrepancyKN, `Spectre, `SpectreKN, `LatinSeq, `Intercalates, `Sequential, `Schedules, `OneFactorizations].contains m.getRoot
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
  for t in [``Discrepancy.theorem_discrepancy, ``Discrepancy.theorem_emptyBoxes, ``Discrepancy.theorem_existence, ``Spectre.theoremTrilinear, ``Spectre.theoremSections, ``DiscrepancyKN.theorem_discrepancy, ``DiscrepancyKN.theorem_emptyBoxes, ``DiscrepancyKN.theorem_existence, ``SpectreKN.trilinear, ``SpectreKN.sections] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a} in {t}"
  logInfo m!"modules: {proj.size}, constants: {total}, suspicious declarations: none"
  logInfo m!"modules without constants: {importOnly}"
