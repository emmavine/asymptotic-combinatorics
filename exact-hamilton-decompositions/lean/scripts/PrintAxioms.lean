module

public import Solution
public import Decomp.Tests
meta import Lean

/-!
Final checks, run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`).
This file is not part of a library.
-/

open Lean Elab Command

/-! The statements are theorems. -/

example : Decomp.OddGraphTheorem := Decomp.oddGraphTheorem_unconditional

example : Decomp.MiddleLevelsTheorem := Decomp.middleLevelsTheorem_unconditional

example : Decomp.Count.OddGraphCounting := Decomp.Count.oddGraphCounting

example : Decomp.Count.MiddleLevelsCounting := Decomp.Count.middleLevelsCounting

example : Decomp.JohnsonTheorem := Decomp.johnsonTheorem_unconditional

example : Decomp.CountLarge.JohnsonCountingAll := Decomp.CountLarge.johnsonCounting_all

example : Decomp.Pattern.CriterionTheorem := Decomp.Pattern.criterion

/-! Axioms. -/

#print axioms Decomp.Meaning.hasExactDecomposition_iff
#print axioms Decomp.Meaning.numDec_eq_partitions
#print axioms Decomp.oddGraphTheorem_unconditional
#print axioms Decomp.middleLevelsTheorem_unconditional
#print axioms Decomp.Count.oddGraphCounting
#print axioms Decomp.Count.middleLevelsCounting
#print axioms Decomp.johnsonTheorem_unconditional
#print axioms Decomp.CountLarge.johnsonCounting_all
#print axioms Decomp.Pattern.criterion

/-! Every constant of every module of the repository: no axiom, no unsafe or opaque declaration, no `sorry`. The compiled files are read directly,
with the private declarations and the proofs: a `module` file only sees the public part. -/

run_cmd do
  let proj := (← getEnv).header.moduleNames.filter fun m => [`Decomp, `ArcMarginals, `Solution].contains m.getRoot
  let mut total := 0
  let mut bad : Array String := #[]
  for m in proj do
    let f ← findOLean m
    let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
    let some (data, _) := parts.back? | throwError "no data for {m}"
    for (n, ci) in data.constNames.zip data.constants do
      total := total + 1
      if ci.isUnsafe && !n.isInternalDetail then bad := bad.push s!"unsafe {n}"
      if ci matches .axiomInfo _ then bad := bad.push s!"axiom {n}"
      if ci matches .opaqueInfo _ then bad := bad.push s!"opaque {n}"
      let used := ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[])
      if used.contains ``sorryAx then bad := bad.push s!"sorry {n}"
  unless bad.isEmpty do throwError "suspicious declarations: {bad}"
  for t in [``Decomp.Meaning.hasExactDecomposition_iff, ``Decomp.Meaning.numDec_eq_partitions, ``Decomp.oddGraphTheorem_unconditional,
      ``Decomp.middleLevelsTheorem_unconditional, ``Decomp.Count.oddGraphCounting, ``Decomp.Count.middleLevelsCounting,
      ``Decomp.johnsonTheorem_unconditional, ``Decomp.CountLarge.johnsonCounting_all, ``Decomp.Pattern.criterion] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a} in {t}"
  logInfo m!"modules: {proj.size}, constants: {total}, suspicious declarations: none"
