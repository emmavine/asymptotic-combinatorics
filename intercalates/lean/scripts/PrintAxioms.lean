module

public import Intercalates
public import LatinSeq.Theorem
public import Variance.TheoremVariance
meta import Lean

/-!
Final checks, run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`).
This file is not part of a library.
-/

open Lean Elab Command

/-! The statements are theorems. -/

example : LatinSeq.TheoremEntropy := LatinSeq.theoremEntropy

example : LatinSeq.TheoremEntropyLinear := LatinSeq.theoremEntropyLinear

example : LatinSeq.TheoremTV := LatinSeq.theoremTV

example : LatinSeq.TheoremTVLinear := LatinSeq.theoremTVLinear

example : Intercalates.TheoremNormal := Intercalates.theoremNormal

example : Intercalates.TheoremMean := Intercalates.theoremMean

example : Intercalates.TheoremRows := Intercalates.Extra.theoremRows

example : Intercalates.TheoremSubsquares := Intercalates.Extra.theoremSubsquares

example : Variance.TheoremSecondMoment := Variance.theoremSecondMoment

example : Variance.TheoremVariance := Variance.theoremVariance

example : Variance.Rate.EntropyRate := Variance.Rate.entropyRate

/-! Axioms. -/

#print axioms LatinSeq.theoremEntropy
#print axioms LatinSeq.theoremEntropyLinear
#print axioms LatinSeq.theoremTV
#print axioms LatinSeq.theoremTVLinear
#print axioms Intercalates.theoremNormal
#print axioms Intercalates.theoremMean
#print axioms Intercalates.Extra.theoremRows
#print axioms Intercalates.Extra.theoremSubsquares
#print axioms Variance.theoremSecondMoment
#print axioms Variance.theoremVariance
#print axioms Variance.Rate.entropyRate
#print axioms LatinSeq.numLatin_div_Pz
#print axioms GrayCodes.bregmanBound_proved
#print axioms GrayCodes.vdwBound_proved

/-! Every constant of every module of the repository: no axiom, no unsafe or opaque declaration, no `sorry`.
Moreover, the modules whose name is a prefix of the name of another module contain no constant at all. They only import other
modules, and `scripts/kernel_check.sh` leaves them out for this reason. -/

run_cmd do
  -- A separate environment with every private declaration and proof: a `module` file only sees the public part.
  let env ← importModules (#[`Intercalates, `Variance.TheoremVariance].map fun m => { module := m }) {}
  let mods := env.header.moduleNames
  let isProj (m : Name) := [`OneFactorizations, `Schedules, `LatinSeq, `Intercalates, `Discrepancy, `GrayCodes, `Variance].contains m.getRoot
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
  for t in [``LatinSeq.theoremEntropy,
      ``LatinSeq.theoremEntropyLinear,
      ``LatinSeq.theoremTV,
      ``LatinSeq.theoremTVLinear,
      ``Intercalates.theoremNormal,
      ``Intercalates.theoremMean,
      ``Intercalates.Extra.theoremRows,
      ``Intercalates.Extra.theoremSubsquares,
      ``Variance.theoremSecondMoment,
      ``Variance.theoremVariance,
      ``Variance.Rate.entropyRate] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a} in {t}"
  logInfo m!"modules: {proj.size}, constants: {total}, suspicious declarations: none"
  logInfo m!"modules without constants: {importOnly}"
