module

public import Mathlib

@[expose] public section

/-!
# Partial transversals, partial diagonals and matchings of triples

The asymptotic statements are propositions. In each statement the error
constant and the threshold are chosen before the order and the object.
All counts use finite sets, so no ordering factor is part of a count.
-/

namespace NearTransversals

open Finset

abbrev Square (n : ℕ) := Fin n → Fin n → Fin n
abbrev Cell (n : ℕ) := Fin n × Fin n

/-- Each row and each column is a bijection onto the symbols.
Adapted from latin-marginals, Marginals.Statement. -/
def IsLatin {n : ℕ} (L : Square n) : Prop :=
  (∀ i, Function.Bijective fun j => L i j) ∧ (∀ j, Function.Bijective fun i => L i j)

instance {n : ℕ} : DecidablePred (IsLatin (n := n)) := fun _ => by
  unfold IsLatin
  infer_instance

/-- A set of cells has as many distinct rows, columns and symbols as cells. -/
def Compatible {n : ℕ} (L : Square n) (S : Finset (Cell n)) : Prop :=
  (S.image Prod.fst).card = S.card ∧ (S.image Prod.snd).card = S.card ∧
  (S.image fun c => L c.1 c.2).card = S.card

instance {n : ℕ} (L : Square n) : DecidablePred (Compatible L) := fun _ => by
  unfold Compatible
  infer_instance

/-- An unordered partial transversal of size k. -/
def IsPartialTransversal {n : ℕ} (L : Square n) (k : ℕ) (S : Finset (Cell n)) : Prop :=
  S.card = k ∧ Compatible L S

def transversals {n : ℕ} (L : Square n) (k : ℕ) : Finset (Finset (Cell n)) :=
  (univ.powersetCard k).filter (Compatible L)

/-- The number T_k(L) of unordered partial transversals. -/
def count {n : ℕ} (L : Square n) (k : ℕ) : ℕ := (transversals L k).card

@[simp] theorem mem_transversals {n : ℕ} {L : Square n} {k : ℕ} {S : Finset (Cell n)} :
    S ∈ transversals L k ↔ IsPartialTransversal L k S := by
  simp [transversals, IsPartialTransversal]

theorem count_zero {n : ℕ} (L : Square n) : count L 0 = 1 := by
  have h : Compatible L ∅ := by simp [Compatible]
  simp [count, transversals, h, Finset.filter_singleton]

/-- The cyclic square of order three. -/
def cyclicThree : Square 3 := fun i j => i + j

theorem cyclicThree_latin : IsLatin cyclicThree := by decide

theorem cyclicThree_diagonal :
    IsPartialTransversal cyclicThree 2 {(0, 0), (1, 1)} := by
  unfold IsPartialTransversal
  decide

theorem cyclicThree_conflict :
    ¬ IsPartialTransversal cyclicThree 2 {(0, 1), (1, 0)} := by
  unfold IsPartialTransversal
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem cyclicThree_count : count cyclicThree 2 = 9 := by decide

noncomputable section

/-- The falling factorial (n)_k, viewed as a real number. -/
def falling (n k : ℕ) : ℝ := n.descFactorial k

def latinFactor (n k : ℕ) : ℝ :=
  falling n k ^ 3 / ((k.factorial : ℝ) * (n : ℝ) ^ k)

def latinMain (n k : ℕ) : ℝ :=
  latinFactor n k * Real.exp (-((k : ℝ) ^ 2) / (2 * (n : ℝ) ^ 2))

/-- The relative error is at most C divided by the square root of n. -/
def RelativeEstimate (C : ℝ) (n : ℕ) (actual main : ℝ) : Prop :=
  |actual - main| ≤ C / Real.sqrt n * main

/-- Near transversals, of size n - 1. -/
def NearEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ L : Square n, IsLatin L →
    RelativeEstimate C n (count L (n - 1)) (latinMain n (n - 1))

/-- Every sufficiently large Latin square admits a partial transversal of size n - 1. -/
def NearExistence : Prop :=
  ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ L : Square n, IsLatin L →
    ∃ S : Finset (Cell n), IsPartialTransversal L (n - 1) S

/-- Uniform estimate for Latin squares, including k = 0 and k = n - 1. -/
def LatinEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ L : Square n, IsLatin L →
    ∀ k < n, RelativeEstimate C n (count L k) (latinMain n k)

abbrev Array3 (n : ℕ) := Fin n → Fin n → Fin n → ℝ
abbrev Entry (n : ℕ) := Fin n × Fin n × Fin n

/-- Nonnegative entries and all axial line sums equal to one.
The three line conditions are adapted from latin-marginals, Marginals.Statement. -/
structure Polystochastic {n : ℕ} (w : Array3 n) : Prop where
  nonneg : ∀ i j z, 0 ≤ w i j z
  symbol : ∀ i j, ∑ z, w i j z = 1
  column : ∀ i z, ∑ j, w i j z = 1
  row : ∀ j z, ∑ i, w i j z = 1

def Diagonal {n : ℕ} (S : Finset (Entry n)) : Prop :=
  (S.image Prod.fst).card = S.card ∧ (S.image fun t => t.2.1).card = S.card ∧
  (S.image fun t => t.2.2).card = S.card

instance {n : ℕ} : DecidablePred (Diagonal (n := n)) := fun _ => by
  unfold Diagonal
  infer_instance

def diagonals (n k : ℕ) : Finset (Finset (Entry n)) :=
  (univ.powersetCard k).filter Diagonal

/-- Partial permanent. A diagonal of weight zero contributes zero. -/
def permanent {n : ℕ} (w : Array3 n) (k : ℕ) : ℝ :=
  ∑ S ∈ diagonals n k, ∏ t ∈ S, w t.1 t.2.1 t.2.2

def kappa {n : ℕ} (w : Array3 n) : ℝ :=
  (∑ i, ∑ j, ∑ z, w i j z ^ 2) / (n : ℝ) ^ 2

def weightedMain {n : ℕ} (w : Array3 n) (k : ℕ) : ℝ :=
  latinFactor n k * Real.exp (-(kappa w * (k : ℝ) ^ 2) / (2 * (n : ℝ) ^ 2))

/-- The dimension-three weighted estimate, for a specified range of sizes. -/
def WeightedEstimate (sizes : ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ w : Array3 n,
    Polystochastic w → ∀ k < n, sizes n k →
      RelativeEstimate C n (permanent w k) (weightedMain w k)

def NearSize (n k : ℕ) : Prop := k = n - 1
def AllSizes (_ _ : ℕ) : Prop := True

/-- A triple system has blocks of size three. Each pair of distinct points
lies in exactly one block. Adapted from abelian-resolutions, Resolutions.Statement. -/
def IsSteiner {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  (∀ t ∈ E, t.card = 3) ∧ ∀ x y : Fin n, x ≠ y → ∃! t, t ∈ E ∧ x ∈ t ∧ y ∈ t

/-- The number of unordered sets of k pairwise disjoint blocks. -/
def matchingCount {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) : ℕ := by
  classical
  exact ((E.powersetCard k).filter fun M => (M : Set (Finset (Fin n))).Pairwise Disjoint).card

def steinerFactor (n k : ℕ) : ℝ :=
  falling n (3 * k) / ((k.factorial : ℝ) * (6 * (n : ℝ)) ^ k)

def steinerMain (n k : ℕ) : ℝ :=
  steinerFactor n k * Real.exp (2 * (k : ℝ) / n - 3 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2)

/-- Uniform estimate for Steiner triple systems. Natural division is the floor. -/
def SteinerEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ E : Finset (Finset (Fin n)),
    IsSteiner E → ∀ k < n / 3, RelativeEstimate C n (matchingCount E k) (steinerMain n k)

/-- The additional uniform bound after removing the factorial factor.
For h = 3 use 1 / sqrt n and for h ≥ 4 use 1 / n. -/
def refinedRate (n h : ℕ) : ℝ :=
  if 4 ≤ h then 1 / (n : ℝ) else 1 / Real.sqrt n

def RefinedEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
    (∀ L : Square n, IsLatin L → ∀ k < n,
      |(count L k : ℝ) - latinMain n k| ≤ C * refinedRate n (3 * (n - k)) * latinFactor n k) ∧
    (∀ E : Finset (Finset (Fin n)), IsSteiner E → ∀ k < n / 3,
      |(matchingCount E k : ℝ) - steinerMain n k| ≤ C * refinedRate n (n - 3 * k) * steinerFactor n k)

end

end NearTransversals
