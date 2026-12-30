module

public import Solution
meta import Lean

/-!
# Comparing Challenge and Solution

Compare the five result types and every declaration of the statement
module, including the structure, recursors, projections and auxiliary
proofs. The two versions use the same names, so we read the compiled
challenge directly. Only the five exercise proofs may differ.
-/

open Lean Elab Command

/-- All the declarations of a compiled module, with the private ones and the proofs. -/
meta def declarations (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"no data for {m}")
  return data.constNames.zip data.constants

meta def exercises : List Name :=
  [`PermutationDecompositions.complete_transpositions,
   `PermutationDecompositions.bubble_sort,
   `PermutationDecompositions.small_supports,
   `PermutationDecompositions.many_factors,
   `PermutationDecompositions.petersen_powers]

meta def supportNames : List Name :=
  [`PermutationDecompositions.BubbleSort,
   `PermutationDecompositions.CompleteTranspositions,
   `PermutationDecompositions.Estimate,
   `PermutationDecompositions.Estimate._proof_1,
   `PermutationDecompositions.ManyFactors,
   `PermutationDecompositions.PairVertex,
   `PermutationDecompositions.PetersenPowers,
   `PermutationDecompositions.SmallSupports,
   `PermutationDecompositions.Sparse,
   `PermutationDecompositions.Sparse.casesOn,
   `PermutationDecompositions.Sparse.faithful,
   `PermutationDecompositions.Sparse.generates,
   `PermutationDecompositions.Sparse.incidence,
   `PermutationDecompositions.Sparse.inverse,
   `PermutationDecompositions.Sparse.large,
   `PermutationDecompositions.Sparse.mk,
   `PermutationDecompositions.Sparse.mk._flat_ctor,
   `PermutationDecompositions.Sparse.one,
   `PermutationDecompositions.Sparse.rec,
   `PermutationDecompositions.Sparse.recOn,
   `PermutationDecompositions.Sparse.size,
   `PermutationDecompositions.adjacentSwaps,
   `PermutationDecompositions.adjacentSwaps.match_1,
   `PermutationDecompositions.allSwaps,
   `PermutationDecompositions.cartesian,
   `PermutationDecompositions.cartesian._proof_1,
   `PermutationDecompositions.cartesian._proof_2,
   `PermutationDecompositions.cartesian._proof_3,
   `PermutationDecompositions.cartesian._proof_4,
   `PermutationDecompositions.cayley,
   `PermutationDecompositions.cayley._proof_1,
   `PermutationDecompositions.cayley._proof_2,
   `PermutationDecompositions.exactPartitions,
   `PermutationDecompositions.hamiltonianCycles,
   `PermutationDecompositions.perfectMatchings,
   `PermutationDecompositions.petersen,
   `PermutationDecompositions.petersen._proof_1,
   `PermutationDecompositions.petersen._proof_2]

meta def expected := supportNames ++ exercises

meta def sameDeclaration (x y : ConstantInfo) : Bool := Id.run do
  unless x.name == y.name && x.levelParams == y.levelParams && x.type == y.type do
    return false
  if x.isUnsafe || x.isPartial || y.isUnsafe || y.isPartial then return false
  if y.getUsedConstantsAsSet.contains ``sorryAx then return false
  if exercises.contains x.name then
    match x,y with
    | .thmInfo a, .thmInfo _ => return a.value.getUsedConstants.contains ``sorryAx
    | _,_ => return false
  match x with
  | .axiomInfo _ | .opaqueInfo _ => return false
  | _ => pure ()
  return supportNames.contains x.name && x == y

meta def compareAll (lhs rhs : Array (Name × ConstantInfo)) : Except String Unit := do
  unless lhs.size == expected.length && rhs.size == expected.length do
    throw "Unexpected number of declarations"
  for n in expected do
    let some (_,x) := lhs.find? (·.1 == n) | throw s!"Missing in Challenge: {n}"
    let some (_,y) := rhs.find? (·.1 == n) | throw s!"Missing in Solution: {n}"
    unless x.name == n && sameDeclaration x y do throw s!"Different declarations: {n}"

set_option maxHeartbeats 0 in
run_cmd do
  let challenge ← declarations `Challenge
  let env ← getEnv
  let mut solution := #[]
  for m in #[`PermutationDecompositions.Statement,
      `PermutationDecompositions.PermutationResult, `PermutationDecompositions.Main] do
    unless env.header.moduleNames.contains m do throwError "Module not in Solution: {m}"
    let entries ← declarations m
    if m == `PermutationDecompositions.Statement then
      unless entries.size == supportNames.length do throwError "Unexpected statement module"
      solution := solution ++ entries
    else
      solution := solution ++ entries.filter fun (n,_) => exercises.contains n
  match compareAll challenge solution with
  | .error msg => throwError "{msg}"
  | .ok _ =>
    logInfo m!"Identical supporting declarations: {supportNames.length}"
    logInfo m!"Identical statements: {exercises}"
