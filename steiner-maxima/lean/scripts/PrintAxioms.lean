module

public import Solution
meta import Lean

/-!
# Axioms of the three results

Read private theorem bodies in the project libraries, including generated
declarations. Check the dependencies at the Mathlib boundary with
Lean.collectAxioms. Nothing in this script participates in the proofs.
-/

open Lean Elab Command

/-- All the declarations of a compiled module, with the private ones and the proofs. -/
meta def declarations (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
  let some (data, _) := parts.back? | throw (IO.userError s!"no data for {m}")
  return data.constNames.zip data.constants

open SteinerMaxima

example : AffineTriples := affine_triples
example : ProjectiveTriples := projective_triples
example : AffineQuadruples := affine_quadruples

#print axioms affine_triples
#print axioms projective_triples
#print axioms affine_quadruples

meta def targets : Array Name :=
  #[``affine_triples, ``projective_triples, ``affine_quadruples]

meta def packages : List Name :=
  [`NearTransversals, `PerfectCovers, `SteinerMatchings, `SteinerMaxima, `Solution]

/-- Code emitted by Lean for one inductive type and three structural recursions.
No safe declaration in the solution may use any of these names. -/
meta def compiled : List (Name × Name) :=
  [(`NearTransversals.Kind.ctorIdx._impl, `NearTransversals.Kind.ctorIdx),
   (`SteinerMaxima.Equations.X._unsafe_rec, `SteinerMaxima.Equations.X),
   (`SteinerMaxima.Pinned.price._unsafe_rec, `SteinerMaxima.Pinned.price),
   (`SteinerMaxima.Rank.errors._unsafe_rec, `SteinerMaxima.Rank.errors)]

meta def std : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound].qsort Name.lt

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let proj := env.header.moduleNames.filter fun n => packages.contains n.getRoot
  unless proj.size == 396 && proj.contains `Solution do
    throwError "Unexpected set of imported modules ({proj.size})"
  for n in targets do
    unless env.contains n do throwError "Missing declaration {n}"
    let ax := (← liftCoreM (collectAxioms n)).qsort Name.lt
    unless ax == std do throwError "Unexpected axioms for {n}: {ax}"
  let mut namedTheorems : NameSet := {}
  let mut entries : Nat := 0
  let mut generated : NameSet := {}
  let mut localNames : NameSet := {}
  let mut allDeps : NameSet := {}
  for m in proj do
    for (n,c) in ← declarations m do
      entries := entries + 1
      localNames := localNames.insert n
      match c with
      | .axiomInfo _ | .opaqueInfo _ => throwError "Forbidden declaration: {n}"
      | .thmInfo t =>
        if targets.contains n then namedTheorems := namedTheorems.insert n
        if t.value.getUsedConstants.contains ``sorryAx then throwError "Placeholder in {n}"
      | _ => pure ()
      if c.isUnsafe || c.isPartial then
        let some (_,original) := compiled.find? (·.1 == n)
          | throwError "Unexpected generated name: {n}"
        unless (original == `NearTransversals.Kind.ctorIdx && c.isUnsafe ||
            original != `NearTransversals.Kind.ctorIdx && c.isPartial) do
          throwError "Unexpected safety annotation on {n}"
        unless c matches .defnInfo _ do throwError "Expected generated definition: {n}"
        generated := generated.insert n
      else
        for d in c.getUsedConstantsAsSet do
          if d == ``sorryAx || compiled.any (·.1 == d) then throwError "Forbidden dependency of {n}: {d}"
          allDeps := allDeps.insert d
  unless namedTheorems.size == targets.size do throwError "Missing theorem body"
  for (n, original) in compiled do
    unless generated.contains n && localNames.contains original do
      throwError "Incomplete generated pair: {n}, {original}"
  let mut ext : Nat := 0
  let mut ax : NameSet := {}
  for d in allDeps do
    if localNames.contains d then continue
    let some info := env.find? d | throwError "Missing external reference: {d}"
    if info.isUnsafe || info.isPartial then throwError "External code used in proof: {d}"
    ext := ext + 1
    for a in ← liftCoreM (collectAxioms d) do
      unless std.contains a do throwError "Unexpected axiom {a} in {d}"
      ax := ax.insert a
  unless ax.toArray.qsort Name.lt == std do throwError "Different axiom set"
  logInfo m!"Proof modules: {proj.size - 1}, entries: {entries}, external names: {ext}"
  logInfo m!"Unreferenced runtime definitions: {generated.toArray.qsort Name.lt}"
  logInfo m!"Checked all local declarations. Axioms: {ax.toArray.qsort Name.lt}"
