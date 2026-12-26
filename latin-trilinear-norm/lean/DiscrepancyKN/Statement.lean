module

public import Sequential.Statement

/-!
# Discrepancy of random one-factorizations of complete graphs

`N = 2n`. A numbered one-factorization `F` of `K_N` (`Sequential.IsOneFactorization`, a file which uses Mathlib only)
is a list of `N - 1` perfect matchings, each given as an involution, which cover every edge once. For a set `X` of
colours and sets `Y`, `Z` of vertices, `numPairs F X Y Z` is the number of pairs `(c, u)` with `c ∈ X`, `u ∈ Y` and
`F c u ∈ Z`, that is, the number of ordered pairs `(u, w) ∈ Y × Z` whose edge has a colour in `X`.
-/

@[expose] public section


namespace DiscrepancyKN

open Finset Filter Topology Sequential

variable {N : ℕ}

def numPairs (F : Fin (N - 1) → Equiv.Perm (Fin N)) (X : Finset (Fin (N - 1))) (Y Z : Finset (Fin N)) : ℕ :=
  ((X ×ˢ Y).filter fun p => F p.1 p.2 ∈ Z).card

/-- All boxes have the discrepancy of a random set, up to the constant `A`. -/
def LowDiscrepancy (A : ℝ) (F : Fin (N - 1) → Equiv.Perm (Fin N)) : Prop :=
  ∀ (X : Finset (Fin (N - 1))) (Y Z : Finset (Fin N)),
    |(numPairs F X Y Z : ℝ) - (X.card : ℝ) * Y.card * Z.card / N| ≤
      A * Real.sqrt ((X.card : ℝ) * Y.card * Z.card)

/-- Every empty box has volume at most `A² N²`. -/
def SmallEmptyBoxes (A : ℝ) (F : Fin (N - 1) → Equiv.Perm (Fin N)) : Prop :=
  ∀ (X : Finset (Fin (N - 1))) (Y Z : Finset (Fin N)), numPairs F X Y Z = 0 →
    (X.card : ℝ) * Y.card * Z.card ≤ A ^ 2 * (N : ℝ) ^ 2

open Classical in
/-- The numbered one-factorizations of `K_N`. -/
noncomputable def factorizations (N : ℕ) : Finset (Fin (N - 1) → Equiv.Perm (Fin N)) :=
  univ.filter IsOneFactorization

open Classical in
/-- The probability of `P` for a uniformly random numbered one-factorization of `K_N`. -/
noncomputable def prob (N : ℕ) (P : (Fin (N - 1) → Equiv.Perm (Fin N)) → Prop) : ℝ :=
  ((factorizations N).filter P).card / (factorizations N).card

/-- **Theorem.** -/
def TheoremDiscrepancy : Prop :=
  ∃ A > (0 : ℝ), Tendsto (fun n => prob (2 * n) (LowDiscrepancy A)) atTop (𝓝 1)

def TheoremEmptyBoxes : Prop :=
  ∃ A > (0 : ℝ), Tendsto (fun n => prob (2 * n) (SmallEmptyBoxes A)) atTop (𝓝 1)

def TheoremExistence : Prop :=
  ∃ A > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ F : Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n)),
    IsOneFactorization F ∧ LowDiscrepancy A F

end DiscrepancyKN
