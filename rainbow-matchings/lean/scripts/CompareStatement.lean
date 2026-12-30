module

public import Solution
meta import Lean

/-!
# Compare the two interfaces after the build

Read the compiled exercise module as data, outside the proof environment.
Compare all types and universe parameters. For definitions, auxiliary
proofs, the inductive predicate, its constructor and its recursor, compare
the complete declaration data, including the reduction rules. Only the
three exercises may use a placeholder. One automatically generated proof
of `Nat.AtLeastTwo (1 + 1)` occurs twice in the library and once in the
exercise file. Check both proofs before substituting the shared name.
-/

open Lean Elab Command

meta def readConstants (m : Name) : IO (Array ConstantInfo) := do
  let file ← findOLean m
  let parts ← readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"Missing data for {m}")
  unless data.isModule do throw (IO.userError s!"Wrong module format for {m}")
  let deps := (data.imports.map (·.module)).filter (· != `Init)
  if m == `Challenge && deps != #[`Mathlib] then
    throw (IO.userError "Challenge must import Mathlib alone")
  if m == `Solution && deps != #[`RainbowMatchings.Complete] then
    throw (IO.userError "Solution must import RainbowMatchings.Complete alone")
  return data.constants

set_option maxHeartbeats 8000000 in
run_cmd do
  let expected := #[`RainbowMatchings.leading, `RainbowMatchings.corrected, `RainbowMatchings.all_orders]
  let imports := (← getEnv).header.moduleNames
  if imports.contains `Challenge then throwError "Solution depends on Challenge"
  let challenge ← readConstants `Challenge
  let mut solution : NameMap ConstantInfo := {}
  -- Only these three definitions from Coefficients occur in the public statements.
  let weights := #[`RainbowMatchings.t, `RainbowMatchings.wt, `RainbowMatchings.b]
  let series := #[`RainbowMatchings.packingSeries, `RainbowMatchings.logWeight,
    `RainbowMatchings.multiplierSeries, `RainbowMatchings.Multipliers, `RainbowMatchings.euler,
    `RainbowMatchings.eulerValue, `RainbowMatchings.profile, `RainbowMatchings.expansion,
    `RainbowMatchings.AllOrders]
  for m in #[`RainbowMatchings.Statement, `RainbowMatchings.Coefficients,
      `RainbowMatchings.Orders.Statement, `RainbowMatchings.Main, `RainbowMatchings.Complete,
      `Solution] do
    unless imports.contains m do throwError "Missing module {m}"
    for c in ← readConstants m do
      if m == `RainbowMatchings.Coefficients && !weights.contains c.name then continue
      if solution.contains c.name then throwError "Duplicate proof declaration {c.name}"
      solution := solution.insert c.name c
  -- Check the duplicate certificate in full before renaming its one use.
  let shared := `RainbowMatchings.reference._proof_1
  let duplicate := `RainbowMatchings.multiplierSeries._proof_1
  let product := `RainbowMatchings.multiplierSeries
  let some (.thmInfo a) := solution.find? shared | throwError "Missing shared certificate"
  let some (.thmInfo b) := solution.find? duplicate | throwError "Missing second certificate"
  let renamed := ConstantInfo.thmInfo { b with name := shared, all := [shared] }
  unless b.all == [duplicate] && renamed == ConstantInfo.thmInfo a do
    throwError "Different proofs of the numeral instance"
  let some (.defnInfo d) := solution.find? product | throwError "Missing multiplier series"
  unless d.value.getUsedConstantsAsSet.contains duplicate do
    throwError "Missing use of the numeral instance"
  let body := d.value.replace fun e =>
    if e.isConstOf duplicate then some (mkConst shared e.constLevels!) else none
  solution := (solution.erase duplicate).insert product (.defnInfo { d with value := body })
  let mut compared : NameSet := {}
  let mut definitions : Nat := 0
  let mut certificates : Nat := 0
  let mut structural : Nat := 0
  let mut exercises : Array Name := #[]
  for c in challenge do
    let n := c.name
    if compared.contains n then throwError "Duplicate declaration in Challenge for {n}"
    compared := compared.insert n
    let some s := solution.find? n | throwError "Missing declaration {n} in Solution"
    unless c.levelParams == s.levelParams && c.type == s.type do
      throwError "Different types for {n}"
    let hole := c.getUsedConstantsAsSet.contains ``sorryAx
    match c, s with
    | .thmInfo _, .thmInfo _ =>
      if hole then
        exercises := exercises.push n
      else
        unless c == s do throwError "Different auxiliary proofs for {n}"
        certificates := certificates + 1
    | .defnInfo _, .defnInfo _ =>
      if hole then throwError "Incomplete definition {n}"
      unless c == s do throwError "Different definitions for {n}"
      definitions := definitions + 1
    | .inductInfo _, .inductInfo _
    | .ctorInfo _, .ctorInfo _
    | .recInfo _, .recInfo _ =>
      if hole then throwError "Incomplete structural declaration {n}"
      unless c == s do throwError "Different structural declarations for {n}"
      structural := structural + 1
    | _, _ => throwError "Unexpected declaration kind for {n}"
  for (n, _) in solution do
    unless compared.contains n do throwError "Missing declaration in Challenge for {n}"
  for n in weights ++ series do
    let some (.defnInfo _) := solution.find? n | throwError "Missing definition {n}"
    unless compared.contains n do throwError "Unchecked definition {n}"
  unless exercises.size == expected.size && expected.all exercises.contains do
    throwError "Unexpected list of exercises {exercises}"
  unless structural == 3 do throwError "Unexpected structural declaration count {structural}"
  logInfo m!"Identical definitions: {definitions}. Identical auxiliary proofs: {certificates}."
  logInfo m!"Identical inductive, constructor and recursor declarations: {structural}."
  logInfo m!"Checked one duplicate numeral certificate before identifying its uses."
  logInfo m!"Checked the expansion definitions {weights ++ series}."
  logInfo m!"Identical statements for {exercises}."
