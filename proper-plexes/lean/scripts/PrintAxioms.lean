module

public import Solution
meta import Lean

/-!
# Axiom and declaration checks

The twelve checks below use the incidence and counting definitions.
No declaration from Challenge is imported.
-/

open ProperPlex Finset

example : DensePlexes := dense_plexes

example : Pula := proper_plexes

example : OrderedPartitions := ordered_partitions

example : Rate.DenseRate := dense_rate

example : Rate.OrderedRate := ordered_rate

example {n k : ℕ} (hn : 0 < n) (he : Even n) (hk : Odd k)
    (s : Finset (Fin n × Fin n)) : ¬ Plex (latin (cyclic n)) k s :=
  cyclic_no_odd hn he hk s

example : LatinObstruction := latin_obstruction

example : SteinerObstruction := steiner_obstruction

example (α : ℝ) (ha : 0 < α) (m : ℕ) (hm : 2 ≤ m) :
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        PartSizes α n (latinOK n) k → ∃ c, Partition (latin L) k c) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        PartSizes α ((n-1)/2) (steinerOK n) k → ∃ c, Partition (steiner B) k c) :=
  ordered_existence α ha m hm

example (α : ℝ) (ha : 0 < α) (hu : α < 1/2) :
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : ℕ,
        Dense α n k → latinOK n k → ∃ s, Plex (latin L) k s) ∧
      (∀ B : System n, IsSteiner B → ∀ k : ℕ,
        Dense α ((n-1)/2) k → steinerOK n k → ∃ s, Plex (steiner B) k s) :=
  dense_existence α ha hu

example : ∃ n₀ : ℕ, ∀ n ≥ n₀, Odd n → ∀ L : Square n, IsLatin L →
    ∃ s, Plex (latin L) ((n-1)/2) s ∧ Plex (latin L) ((n+1)/2) (univ \ s) := odd_split

example : ZeroSumFlows := zero_sum_flows

#print axioms ProperPlex.zero_sum_flows
#print axioms ProperPlex.dense_plexes
#print axioms ProperPlex.proper_plexes
#print axioms ProperPlex.ordered_partitions
#print axioms ProperPlex.dense_rate
#print axioms ProperPlex.ordered_rate
#print axioms ProperPlex.cyclic_no_odd
#print axioms ProperPlex.latin_obstruction
#print axioms ProperPlex.steiner_obstruction
#print axioms ProperPlex.ordered_existence
#print axioms ProperPlex.dense_existence
#print axioms ProperPlex.odd_split

open Lean Elab Command

namespace ProofInspection

meta def targets : Array Name :=
  #[`ProperPlex.dense_plexes,
    `ProperPlex.proper_plexes,
    `ProperPlex.ordered_partitions,
    `ProperPlex.dense_rate,
    `ProperPlex.ordered_rate,
    `ProperPlex.cyclic_no_odd,
    `ProperPlex.latin_obstruction,
    `ProperPlex.steiner_obstruction,
    `ProperPlex.ordered_existence,
    `ProperPlex.dense_existence,
    `ProperPlex.odd_split,
    `ProperPlex.zero_sum_flows]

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
    unless [`ProperPlex, `Solution].contains m.getRoot do continue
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
  unless files == 257 && visible > 0 && total >= visible do
    throwError "Incomplete scan of Solution and the 256 proof modules"
  for n in targets do
    unless proved.contains n do throwError "Theorem missing from private data: {n}"
    let axs ← liftCoreM (collectAxioms n)
    unless axs.size == standard.size && standard.all axs.contains do
      throwError "Unexpected axioms for {n}: {axs}"
  logInfo m!"Modules including Solution: {files}. Visible declarations: {visible}."
  logInfo m!"Declarations including private auxiliaries: {total}. Axioms for all twelve results: {standard}."

end ProofInspection
