module

public import Solution
meta import Lean

/-!
# Proof checks

Report the axioms of the three theorems of the public interface.
Read all project declarations, including private bodies and recursor rules.
-/

open Lean Elab Command

#print axioms RainbowMatchings.leading
#print axioms RainbowMatchings.corrected
#print axioms RainbowMatchings.all_orders

-- This nonrecursive function specifies the body generated for Euler.value.
-- Its first argument stands for the recursive call in the compiler's code.
open RainbowMatchings.Euler in
private noncomputable def recursionTemplate (self : ℕ → (ℕ → ℝ) → ℕ → ℕ → ℝ → ℝ)
    (h : ℕ) (w : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, s, x => x^s * Real.exp (G h w x)
  | r+1, s, x => shift h w (fun t => self h w r t x) s

set_option maxHeartbeats 32000000 in
run_cmd do
  let roots := #[``RainbowMatchings.leading, ``RainbowMatchings.corrected, ``RainbowMatchings.all_orders]
  let env ← getEnv
  let modules := env.header.moduleNames
  if modules.contains `Challenge then throwError "Challenge in proof imports"
  let expected := #[(`NearTransversals, 117), (`SteinerMatchings, 31),
    (`ArrayPermanents, 24), (`RainbowMatchings, 92), (`Solution, 1)]
  for (root, count) in expected do
    let size := (modules.filter fun m => m.getRoot == root).size
    unless size == count do throwError "Unexpected module count for {root}: {size}"
  let project := modules.filter fun m => expected.any (fun e => e.1 == m.getRoot)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut entries := 0
  let mut proofs := 0
  let mut tagCount := 0
  let mut implCount := 0
  let euler := `RainbowMatchings.Euler.value
  let helper := `RainbowMatchings.Euler.value._unsafe_rec
  let mut helperCount := 0
  let tag := `NearTransversals.Kind.ctorIdx._impl
  for m in project do
    let file ← findOLean m
    let parts ← readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
    let some (data, _) := parts.back? | throwError "Missing module data for {m}"
    unless data.isModule do throwError "Unexpected file format for {m}"
    for ci in data.constants do
      let n := ci.name
      entries := entries + 1
      if ci.isTheorem then proofs := proofs + 1
      if let some prev := constants[n]? then
        unless prev == ci do throwError "Conflicting declarations of {n}"
      constants := constants.insert n ci
      if ci matches .axiomInfo _ then throwError "Axiom {n}"
      if ci matches .opaqueInfo _ then throwError "Opaque declaration {n}"
      if ci.isPartial then
        unless n == helper && m == `RainbowMatchings.Euler.Shift do
          throwError "Partial declaration {n}"
        helperCount := helperCount + 1
      if n == euler && m != `RainbowMatchings.Euler.Shift then
        throwError "Unexpected module for the Euler recursion"
      if isExtern env n then throwError "External implementation of {n}"
      let mut used := ci.getUsedConstantsAsSet
      if let .inductInfo info := ci then
        for d in info.ctors ++ info.all do used := used.insert d
      if let .recInfo info := ci then
        for d in info.all do used := used.insert d
        for rule in info.rules do
          used := (used.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
      if used.contains ``sorryAx then throwError "Unfinished declaration {n}"
      if n != helper && used.contains helper then
        throwError "Reference to the generated recursion helper in {n}"
      if used.contains tag then throwError "Reference to the generated tag helper in {n}"
      -- Lean generates one low-level constructor tag reader for Kind.
      -- Check the implementation link, the argument type and the exact operation.
      if let some impl := Compiler.implementedByAttr.getParam? env n then
        unless m == `NearTransversals.RowKinds && n == `NearTransversals.Kind.ctorIdx &&
            impl == tag do throwError "Unexpected implementation of {n}"
        implCount := implCount + 1
      if ci.isUnsafe then
        unless m == `NearTransversals.RowKinds && n == tag do
          throwError "Unsafe declaration {n}"
        let some (.lam _ ty body _) := ci.value? | throwError "Unexpected tag function {n}"
        let .app (.app (.const op _) arg) (.bvar 0) := body | throwError "Unexpected tag body {n}"
        unless ty.isConstOf `NearTransversals.Kind && arg == ty &&
            (op == `getObjTagNat || op == `Lean.getObjTagNat) do
          throwError "Unexpected tag operation in {n}"
        tagCount := tagCount + 1
  unless tagCount == 1 && implCount == 1 do throwError "Unexpected generated tag function count"
  -- Check that the proof uses structural recursion on Nat. The compiler
  -- generates a separate recursive function for execution only.
  let some (.defnInfo parent) := constants[euler]? | throwError "Missing Euler recursion"
  unless parent.safety == .safe && parent.value.getUsedConstantsAsSet.contains `Nat.brecOn do
    throwError "Expected safe structural recursion"
  let some (.defnInfo implementation) := constants[helper]? | throwError "Missing recursion helper"
  unless helperCount == 1 && implementation.safety == .partial &&
      implementation.type == parent.type && implementation.levelParams == parent.levelParams do
    throwError "Unexpected recursion helper"
  let some (.defnInfo spec) := env.find? ``recursionTemplate | throwError "Missing recursion template"
  let .lam _ ty f _ := spec.value | throwError "Unexpected recursion template"
  unless ty == parent.type do throwError "Different recursion types"
  let expression := (f.instantiate1 (mkConst helper)).replace fun e =>
    if e.isConstOf (spec.name ++ `match_1) then
      some (mkConst (euler ++ `match_1) e.constLevels!) else none
  unless implementation.value == expression do throwError "Unexpected generated recursion body"
  for t in roots do
    unless (constants[t]?).any (·.isTheorem) do throwError "Missing theorem {t}"
    let axs ← liftCoreM (collectAxioms t)
    unless axs.size == 3 do throwError "Unexpected axiom count for {t}"
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {t}"
  logInfo m!"Checked {project.size} modules and {entries} declarations with {constants.size} distinct names."
  logInfo m!"Theorem entries: {proofs}. Checked the axioms of {roots.size} theorems."
  logInfo m!"Checked the isolated recursion helper and its safe parent."
  logInfo m!"The only unsafe declaration is the checked constructor tag operation."
