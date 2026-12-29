module

public import Mathlib

/-!
# Counting partial transversals in Latin squares and matchings in Steiner triple systems

The four theorem statements at the end of this file are exercises.
`Solution.lean` imports the proofs under exactly the same names.

Counts refer to unordered sets. In every estimate the constant and the
threshold precede the order, the object and the size. In `theorem_one`
the same pair works for both families and both error bounds.
-/

@[expose] public section

namespace NearTransversals

open Finset

/-! ## Latin squares and partial transversals -/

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

/-- Every sufficiently large Latin square admits a partial transversal of size n - 1. -/
def NearExistence : Prop :=
  ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ L : Square n, IsLatin L →
    ∃ S : Finset (Cell n), IsPartialTransversal L (n - 1) S

/-! ## Steiner triple systems and matchings -/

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

/-! ## Weighted partial diagonals in dimension three -/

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

/-- No restriction beyond the explicit inequality `k < n` in `WeightedEstimate`. -/
def AllSizes (_ _ : ℕ) : Prop := True

/-! ## Error rate and the four statements -/

/-- The uniform error rate after dividing by the factorial factor.
For h = 3 use 1 / sqrt n and for h ≥ 4 use 1 / n. -/
def refinedRate (n h : ℕ) : ℝ :=
  if 4 ≤ h then 1 / (n : ℝ) else 1 / Real.sqrt n

open scoped BigOperators Classical

/-- For every Latin square and every Steiner triple system, both estimates hold
up to the size immediately below the integer bound. Here `n / 3` is natural division. -/
theorem theorem_one :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (∀ L : Square n, IsLatin L → ∀ k < n,
        RelativeEstimate C n (count L k) (latinMain n k) ∧
        |(count L k : ℝ) - latinMain n k| ≤ C * refinedRate n (3 * (n - k)) * latinFactor n k) ∧
      (∀ E : Finset (Finset (Fin n)), IsSteiner E → ∀ k < n / 3,
        RelativeEstimate C n (matchingCount E k) (steinerMain n k) ∧
        |(matchingCount E k : ℝ) - steinerMain n k| ≤
          C * refinedRate n (n - 3 * k) * steinerFactor n k) := by
  sorry

/-- Every sufficiently large Latin square has a partial transversal of size `n - 1`. -/
theorem near_existence : NearExistence := by
  sorry

/-- Uniform relative error for nonnegative arrays with all axial line sums equal to one. -/
theorem weighted_all_sizes : WeightedEstimate AllSizes := by
  sorry

/-- After division by `latinFactor`, the absolute error is at most `C / n`
for `k ≤ n - 2` and at most `C / √n` for `k = n - 1`. -/
theorem weighted_refined :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Array3 n,
      Polystochastic w → ∀ k < n,
      |permanent w k - weightedMain w k| ≤ C * refinedRate n (3 * (n - k)) * latinFactor n k := by
  sorry

end

end NearTransversals
