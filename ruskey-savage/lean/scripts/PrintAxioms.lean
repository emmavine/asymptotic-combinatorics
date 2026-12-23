module

public import RuskeySavage
public import Audit
public import Tests
meta import Lean

/-!
Final checks, run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`).
This file is not part of a library.
-/

open Lean Elab Command

/-! The statement with Mathlib only is a theorem, and it is equivalent to the form used in the proof. -/

example : RSAudit.AsymptoticRuskeySavage := RSAudit.asymptoticRuskeySavage

example : Combined.AsymptoticRS ↔ RSAudit.AsymptoticRuskeySavage := RSAudit.asymptoticRS_iff_standalone

/-! The same statement, written out without any definition of this repository. -/

example : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ M : (SimpleGraph.fromRel fun x y : Fin n → Bool => hammingDist x y = 1).Subgraph, M.IsMatching →
      ∃ (u : Fin n → Bool) (p : (SimpleGraph.fromRel fun x y : Fin n → Bool => hammingDist x y = 1).Walk u u),
        p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges :=
  RSAudit.asymptoticRuskeySavage

/-! Axioms. -/

#print axioms RSAudit.asymptoticRuskeySavage
#print axioms Combined.asymptoticRS
#print axioms RSAudit.asymptoticRS_iff_standalone

/-! Every constant of every module of the repository, `Tests` included: no axiom, no unsafe or opaque declaration, no `sorry`.
Moreover, the modules whose name is a prefix of the name of another module contain no constant at all. They only import other
modules, and `scripts/kernel_check.sh` leaves them out for this reason. -/

run_cmd do
  -- A separate environment with every private declaration and proof: a `module` file only sees the public part.
  let env ← importModules (#[`RuskeySavage, `Audit, `Tests].map fun m => { module := m }) {}
  let mods := env.header.moduleNames
  let isProj (m : Name) := [`RuskeySavage, `Audit, `Tests].contains m.getRoot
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
  for t in [``RSAudit.asymptoticRuskeySavage, ``Combined.asymptoticRS] do
    for a in ← liftCoreM (collectAxioms t) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a} in {t}"
  logInfo m!"modules: {proj.size}, constants: {total}, suspicious declarations: none"
  logInfo m!"modules without constants: {importOnly}"
