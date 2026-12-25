module

public import Marginals
meta import Lean

/-!
Reads the compiled files, after the build (`lake env lean scripts/ScanConstants.lean`). This file is not part of a library.

* Every constant of every module of the project, private ones and proofs included: no axiom, no unsafe or opaque
  declaration, no `sorry`.
* The axioms behind all the constants of Mathlib and of Lean which are used by the project: only the three standard ones.
* The modules whose name is a prefix of the name of another module contain no constant at all. They only import other
  modules, and `scripts/kernel_check.sh` leaves them out for this reason.
-/

open Lean Elab Command

run_cmd do
  let proj := (← getEnv).header.moduleNames.filter fun m => m.getRoot == `Marginals
  let importOnly := proj.filter fun m => proj.any fun m' => m != m' && m.isPrefixOf m'
  let mut own : Std.HashSet Name := {}
  let mut used : Std.HashSet Name := {}
  let mut bad : Array String := #[]
  for m in proj do
    let f ← findOLean m
    let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
    -- the last part contains everything, with the private declarations and the proofs
    let some (data, _) := parts.back? | throwError "no data for {m}"
    let names := Std.HashSet.ofArray data.constNames
    for (part, _) in parts do
      for n in part.constNames do
        unless names.contains n do bad := bad.push s!"{n} is only in the public part"
    for ci in data.constants do
      let n := ci.name
      own := own.insert n
      if importOnly.contains m then bad := bad.push s!"{n} in the module {m}"
      if ci.isUnsafe && !n.isInternalDetail then bad := bad.push s!"unsafe {n}"
      if ci matches .axiomInfo _ then bad := bad.push s!"axiom {n}"
      if ci matches .opaqueInfo _ then bad := bad.push s!"opaque {n}"
      used := used.insertMany ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then used := used.insertMany v.getUsedConstants
  if used.contains ``sorryAx then bad := bad.push "sorry"
  let mut axs : NameSet := {}
  let mut outside : Nat := 0
  for c in used do
    if own.contains c then continue
    outside := outside + 1
    unless (← getEnv).contains c do throwError "unknown constant {c}"
    for a in ← liftCoreM (collectAxioms c) do axs := axs.insert a
  for a in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do bad := bad.push s!"unexpected axiom {a}"
  unless bad.isEmpty do throwError "suspicious declarations: {bad}"
  logInfo m!"modules: {proj.size}, constants: {own.size}, suspicious declarations: none"
  logInfo m!"constants of Mathlib and Lean used: {outside}; axioms behind them: {axs.toList}"
  logInfo m!"modules without constants: {importOnly}"
