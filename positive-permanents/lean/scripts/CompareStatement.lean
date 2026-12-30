module

public import Solution
meta import Lean

/-!
# Comparing statements in two modules with the same declaration names

Challenge depends only on Mathlib. Read its full declarations separately.
Compare every theorem type and all supporting declarations, including
the recursor, projections and auxiliary proofs. Lean generates one
shared proof for a numeral in Challenge and seven separate copies in
the proof modules. Check all seven proofs before identifying their names.
-/

open Lean Elab Command

/-- All the declarations of a compiled module, with the private ones and the proofs. -/
meta def declarations (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"no data for {m}")
  return data.constNames.zip data.constants

meta def exercises : List Name :=
  [`PositivePermanents.diffuse,
   `PositivePermanents.bounded,
   `PositivePermanents.dense_counting,
   `PositivePermanents.dyadic_counting,
   `PositivePermanents.dyadic_lower,
   `PositivePermanents.dyadic_example,
   `PositivePermanents.spectral,
   `PositivePermanents.centered_bound,
   `PositivePermanents.below_two,
   `PositivePermanents.zero_condition,
   `PositivePermanents.mixture_identity,
   `PositivePermanents.mixture_profiles,
   `PositivePermanents.noise_thresholds,
   `PositivePermanents.noise_window,
   `PositivePermanents.minimum_limit,
   `PositivePermanents.minimum_error]

meta def support : List Name :=
  [`ArrayPermanents.Cell,
   `ArrayPermanents.Coord,
   `ArrayPermanents.Diagonal,
   `ArrayPermanents.Point,
   `ArrayPermanents.Polystochastic,
   `ArrayPermanents.Polystochastic.casesOn,
   `ArrayPermanents.Polystochastic.line,
   `ArrayPermanents.Polystochastic.mk,
   `ArrayPermanents.Polystochastic.mk._flat_ctor,
   `ArrayPermanents.Polystochastic.nonneg,
   `ArrayPermanents.Polystochastic.rec,
   `ArrayPermanents.Polystochastic.recOn,
   `ArrayPermanents.Weights,
   `ArrayPermanents.density,
   `ArrayPermanents.diagonals,
   `ArrayPermanents.eval,
   `ArrayPermanents.exceptional,
   `ArrayPermanents.level,
   `ArrayPermanents.multiplier,
   `ArrayPermanents.normalized,
   `ArrayPermanents.permanent,
   `ArrayPermanents.prob,
   `ArrayPermanents.target,
   `ArrayPermanents.target._proof_1,
   `PositivePermanents.Applications.DyadicCounting,
   `PositivePermanents.Below.ZeroCondition,
   `PositivePermanents.BelowTwo,
   `PositivePermanents.Bounded,
   `PositivePermanents.CenteredBound,
   `PositivePermanents.Codegree,
   `PositivePermanents.DenseCounting,
   `PositivePermanents.Diffuse,
   `PositivePermanents.DyadicExample,
   `PositivePermanents.DyadicLower,
   `PositivePermanents.Effect.FineMinimum,
   `PositivePermanents.Effect.benchmark,
   `PositivePermanents.Mixture.Exact,
   `PositivePermanents.Mixture.Profiles,
   `PositivePermanents.Mixture.binomial,
   `PositivePermanents.Mixture.curve,
   `PositivePermanents.Mixture.mix,
   `PositivePermanents.Noise.Admissible,
   `PositivePermanents.Noise.Critical,
   `PositivePermanents.Noise.MinimumLimit,
   `PositivePermanents.Noise.Threshold,
   `PositivePermanents.Noise.base,
   `PositivePermanents.Noise.deficits,
   `PositivePermanents.Noise.errors,
   `PositivePermanents.Noise.minimumValue,
   `PositivePermanents.Noise.shortfall,
   `PositivePermanents.Noise.values,
   `PositivePermanents.Noise.worst,
   `PositivePermanents.Safe,
   `PositivePermanents.Spectral,
   `PositivePermanents.Window,
   `PositivePermanents.Witness,
   `PositivePermanents.lightMass,
   `PositivePermanents.perfectCount,
   `PositivePermanents.second]

meta def shared : Name := `ArrayPermanents.target._proof_2

meta def copies : List Name :=
  [`ArrayPermanents.PartialThree._proof_1,
   `ArrayPermanents.multiplier._proof_1,
   `PositivePermanents.DyadicLower._proof_1,
   `PositivePermanents.Applications.DyadicCounting._proof_1,
   `PositivePermanents.Mixture.curve._proof_1,
   `PositivePermanents.Noise.base._proof_1,
   `PositivePermanents.Effect.benchmark._proof_1]

meta def expected : List Name := exercises ++ support ++ [shared]
meta def required : List Name := exercises ++ support ++ copies

/-- Identify only references to the seven previously checked copies. -/
meta def identify (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => if copies.contains n then some (.const shared us) else none
    | _ => none

meta def checkPair (x y : ConstantInfo) : Bool := Id.run do
  unless x.levelParams == y.levelParams && x.type == y.type do return false
  if x.isUnsafe || x.isPartial || y.isUnsafe || y.isPartial then return false
  if x.getUsedConstantsAsSet.contains ``sorryAx && !exercises.contains x.name then return false
  if y.getUsedConstantsAsSet.contains ``sorryAx then return false
  if x.name == shared then
    match x, y with
    | .thmInfo a, .thmInfo b => return copies.contains b.name && a.value == b.value
    | _, _ => return false
  unless x.name == y.name do return false
  if exercises.contains x.name then
    match x, y with
    | .thmInfo a, .thmInfo _ => return a.value.getUsedConstants.contains ``sorryAx
    | _, _ => return false
  unless support.contains x.name do return false
  match x, y with
  | .defnInfo a, .defnInfo b =>
    return a.value == identify b.value && a.safety == b.safety
  | _, _ => return x == y

meta def compareAll (lhs rhs : Array (Name × ConstantInfo)) : Except String Unit := do
  unless lhs.size == expected.length && rhs.size == required.length do
    throw "Wrong number of declarations"
  for n in copies ++ exercises ++ support do
    let m := if copies.contains n then shared else n
    let some (_,x) := lhs.find? (·.1 == m) | throw s!"Missing in Challenge: {m}"
    let some (_,y) := rhs.find? (·.1 == n) | throw s!"Missing in Solution: {n}"
    unless x.name == m && y.name == n && checkPair x y do throw s!"Different declarations: {n}"

set_option maxHeartbeats 0 in
run_cmd do
  let challenge ← declarations `Challenge
  let env ← getEnv
  let mut solution := #[]
  for m in #[`ArrayPermanents.Statement,
    `ArrayPermanents.Analytic,
    `PositivePermanents.Statement,
    `PositivePermanents.Skeleton,
    `PositivePermanents.Applications.Threshold,
    `PositivePermanents.Below.Zero,
    `PositivePermanents.Mixture.Statement,
    `PositivePermanents.Noise.Statement,
    `PositivePermanents.Effect.Conclusion,
    `PositivePermanents.Principal,
    `PositivePermanents.Main] do
    unless env.header.moduleNames.contains m do throwError "Module not in Solution: {m}"
    let entries ← declarations m
    solution := solution ++ entries.filter fun (n,_) => required.contains n
  match compareAll challenge solution with
  | .error msg => throwError "{msg}"
  | .ok _ =>
    logInfo m!"Identical support declarations: {support.length}, matching copies of {shared}: {copies.length}"
    logInfo m!"Identical statements: {exercises}"
