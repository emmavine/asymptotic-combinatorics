module

public import Solution
meta import Lean

/-!
# Comparing Challenge and Solution

Read the exercise list from its compiled module, which cannot be imported
alongside proofs with the same names. Compare the three types, the complete
set of definitions (including the decidability instance), and the proof
generated for the real literal. Only the bodies of the three named exercises
may differ. Additional or missing declarations in Challenge fail this test.
-/

open Lean Elab Command

/-- All the declarations of a compiled module, with the private ones and the proofs. -/
meta def declarations (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"no data for {m}")
  return data.constNames.zip data.constants

meta def exercises : List Name :=
  [`SteinerMaxima.affine_triples,
   `SteinerMaxima.projective_triples,
   `SteinerMaxima.affine_quadruples]

meta def definitions : List Name :=
  [`SteinerMatchings.Compatible,
   `SteinerMatchings.IsDesign,
   `SteinerMatchings.System,
   `SteinerMatchings.count,
   `SteinerMatchings.instDecidablePredSystemCompatible,
   `SteinerMatchings.mainTerm,
   `SteinerMatchings.matchings,
   `SteinerMaxima.AffineQuadruples,
   `SteinerMaxima.AffineTriples,
   `SteinerMaxima.AtOrder,
   `SteinerMaxima.Coordinates,
   `SteinerMaxima.Model,
   `SteinerMaxima.Optimal,
   `SteinerMaxima.ProjectiveTriples,
   `SteinerMaxima.blocks,
   `SteinerMaxima.classes,
   `SteinerMaxima.scale]

meta def auxiliary : Name := `SteinerMaxima.scale._proof_1

meta def expected : List Name := exercises ++ definitions ++ [auxiliary]

/-- Every name is checked at its declared kind. -/
meta def sameDeclaration (x y : ConstantInfo) : Bool := Id.run do
  unless x.name == y.name && x.levelParams == y.levelParams && x.type == y.type do
    return false
  let n := x.name
  if x.isUnsafe || x.isPartial || y.isUnsafe || y.isPartial then return false
  match x, y with
  | .defnInfo a, .defnInfo b =>
    return definitions.contains n && a.value == b.value &&
      !(a.value.getUsedConstants.contains ``sorryAx)
  | .thmInfo a, .thmInfo b =>
    if b.value.getUsedConstants.contains ``sorryAx then return false
    if n == auxiliary then return a.value == b.value
    return exercises.contains n && a.value.getUsedConstants.contains ``sorryAx
  | _, _ => return false

meta def compareAll (lhs rhs : Array (Name × ConstantInfo)) : Except String Unit := do
  unless lhs.size == expected.length do throw "Unexpected number of declarations in Challenge"
  for n in expected do
    let some (_,x) := lhs.find? (·.1 == n) | throw s!"Missing in Challenge: {n}"
    let some (_,y) := rhs.find? (·.1 == n) | throw s!"Missing in Solution: {n}"
    unless x.name == n && sameDeclaration x y do throw s!"Different declarations: {n}"

set_option maxHeartbeats 0 in
run_cmd do
  let challenge ← declarations `Challenge
  let env ← getEnv
  let mut solution := #[]
  for m in #[`SteinerMatchings.Statement, `SteinerMaxima.Statement, `SteinerMaxima.Main] do
    unless env.header.moduleNames.contains m do throwError "Module not in Solution: {m}"
    let entries ← declarations m
    solution := solution ++ entries.filter fun (n,_) => expected.contains n
  unless solution.size == expected.length do throwError "Wrong number of matching declarations"
  match compareAll challenge solution with
  | .error msg => throwError "{msg}"
  | .ok _ =>
    logInfo m!"Identical definitions: {definitions.length}, auxiliary proof: {auxiliary}"
    logInfo m!"Identical statements: {exercises}"
