module

meta import Lean

/-!
Compares `Challenge.lean` and `Solution.lean`, after the build (`lake env lean scripts/CompareStatement.lean`).
Every declaration of `Challenge` must exist in `Solution` with the same type and, unless it is a theorem, with the same
value.  This file is not part of a library.
-/

open Lean Elab Command

run_cmd do
  let envC ← importModules #[{ module := `Challenge }] {}
  let envS ← importModules #[{ module := `Solution }] {}
  let some idx := envC.getModuleIdx? `Challenge | throwError "module Challenge not found"
  let mut defs : Nat := 0
  let mut thms : Array Name := #[]
  for (n, c) in envC.constants.map₁.toList do
    unless envC.getModuleIdxFor? n == some idx do continue
    let some s := envS.find? n | throwError "{n} is missing in Solution"
    unless c.levelParams == s.levelParams && c.type == s.type do throwError "{n}: different types"
    match c, s with
    | .thmInfo _, .thmInfo _ =>
      if [`CircularSchedules].contains n.getRoot && !n.isInternalDetail &&
        (c.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``sorryAx) then thms := thms.push n
    | _, _ =>
      unless c.value? (allowOpaque := true) == s.value? (allowOpaque := true) do throwError "{n}: different values"
      defs := defs + 1
  let expected := #[`CircularSchedules.theoremDegrees,
    `CircularSchedules.theoremSpectrum,
    `CircularSchedules.theoremCircle,
    `CircularSchedules.theoremGrouping,
    `CircularSchedules.theoremCount,
    `CircularSchedules.ArticleForm.union_is_cycle,
    `CircularSchedules.ArticleForm.compat_adj,
    `CircularSchedules.ArticleForm.prob_unordered,
    `CircularSchedules.ArticleForm.compat_renumber,
    `CircularSchedules.ArticleForm.decomposition,
    `CircularSchedules.ArticleForm.theoremA_degrees,
    `CircularSchedules.ArticleForm.theoremA_spectrum,
    `CircularSchedules.ArticleForm.theoremB,
    `CircularSchedules.ArticleForm.theoremC]
  unless thms.size == expected.size && expected.all thms.contains do throwError "unexpected list of theorems: {thms}"
  logInfo m!"{defs} definitions and other declarations agree; same statements for {thms}"
