module

public import Solution
meta import Lean

/-!
# Axiom and declaration checks

The six checks below are phrased using the predicates in the statement file.
No declaration from Challenge is imported.
-/

open SpectralFactors

example : EigenExistence := eigen_existence
example : EigenCounting := eigen_counting
example : BoundaryExistence := boundary_existence
example : BoundaryCounting := boundary_counting
example : Existence := existence
example : Counting := counting

#print axioms SpectralFactors.eigen_existence
#print axioms SpectralFactors.eigen_counting
#print axioms SpectralFactors.boundary_existence
#print axioms SpectralFactors.boundary_counting
#print axioms SpectralFactors.existence
#print axioms SpectralFactors.counting

open Lean Elab Command

namespace ProofInspection

meta def targets : Array Name :=
  #[`SpectralFactors.eigen_existence,
    `SpectralFactors.eigen_counting,
    `SpectralFactors.boundary_existence,
    `SpectralFactors.boundary_counting,
    `SpectralFactors.existence,
    `SpectralFactors.counting]

meta def standard : Array Name := #[`propext, `Classical.choice, `Quot.sound]

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  unless mods.contains `Solution && !mods.contains `Challenge do
    throwError "Solution must be imported independently of Challenge"
  let mut files : Nat := 0
  let mut visible : Nat := 0
  let mut total : Nat := 0
  let mut proved : NameSet := {}
  for m in mods, exported in env.header.moduleData do
    unless [`SpectralFactors, `ArcMarginals, `Decomp, `Solution].contains m.getRoot do continue
    files := files + 1
    -- Query the environment for every visible declaration.
    for ci in exported.constants do
      visible := visible + 1
      for ax in ← liftCoreM (collectAxioms ci.name) do
        unless standard.contains ax do throwError "Unexpected axiom {ax} in {ci.name}"
    -- Read all three parts to inspect the private proof terms as well.
    let f ← findOLean m
    let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
    let some (data, _) := parts.back? | throwError "Missing data for {m}"
    unless data.constNames.size == data.constants.size do throwError "Incomplete data for {m}"
    for ci in data.constants do
      total := total + 1
      if ci.isAxiom || ci.isUnsafe then throwError "Unexpected declaration {ci.name}"
      if let .opaqueInfo _ := ci then throwError "Opaque declaration {ci.name}"
      if ci.getUsedConstantsAsSet.contains ``sorryAx then
        throwError "Unproved declaration {ci.name}"
      if targets.contains ci.name then
        unless ci matches .thmInfo _ do throwError "Theorem expected for {ci.name}"
        proved := proved.insert ci.name
  unless files == 348 && visible > 0 && total >= visible do
    throwError "Incomplete scan of Solution and the 347 proof modules"
  for n in targets do
    unless proved.contains n do throwError "Theorem missing from private data: {n}"
    let axs ← liftCoreM (collectAxioms n)
    unless axs.size == standard.size && standard.all axs.contains do
      throwError "Unexpected axioms for {n}: {axs}"
  logInfo m!"Modules including Solution: {files}. Visible declarations: {visible}."
  logInfo m!"Declarations including private auxiliaries: {total}. Axioms for all six results: {standard}."

end ProofInspection
