module

public import Mathlib

@[expose] public section

/-!
# Marginals of random Latin squares: the statements to read

This file imports only Mathlib. The ten `sorry` are intentional: these are the statements to be proved. They are proved
under the same names in the modules imported by `Solution.lean`, with the same definitions (`Marginals/Statement.lean`).

* A Latin square of order `n` is an array `L : Fin n → Fin n → Fin n` whose rows and columns are bijections. The cells of a
  given symbol then form a permutation (`IsLatin.symbol` in `Marginals/Checks.lean`).
* A one-factorization of `K_N` is a proper colouring of the edges of `K_N` with `N - 1` colours. Each colour class is then a
  perfect matching (`IsProper.perfect` in `Marginals/Checks.lean`).
* A random Latin square is a function `p ≥ 0` of sum `1` on the finite set of Latin squares. The probability of `L i j = k` is
  the sum of `p L` over the squares with `L i j = k`. The same for a random one-factorization.

**Theorem 1.1** of the article is `Marginals.Full.latin_marginals_interior`; `mainTheorem` is the same statement with the
abbreviations `Tristochastic` and `Realizable`. `powerTheorem` and `boundedTheorem` are the two consequences mentioned after
Theorem 1.1 (upper bounds `n ^ (-β)` and `C / n`). The constants `κ` and `n₀` are chosen after `c` and before `n` and `w`; no
value is given for them.

**Theorem 1.4** is `Marginals.Factor.factorization_marginals_interior`, for one-factorizations of `K_N`, `N` even;
`factorMainTheorem` is the same statement with the abbreviations `Admissible` and `Realizable`.

**Theorem 1.8** is `Marginals.latin_marginals` (Latin squares of even order) and `Marginals.factorization_marginals`
(one-factorizations of `K_N`, `4 ∣ N`). The versions `_radius` have the slightly larger bounds of the end of Section 5.
-/

namespace Marginals

/-- Each row and each column of `L` is a bijection onto the set of symbols. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective fun j => L i j) ∧ (∀ j, Function.Bijective fun i => L i j)

instance {n : ℕ} : DecidablePred (IsLatin (n := n)) := fun _ => by
  unfold IsLatin; infer_instance

/-- The finite set of Latin squares of order `n`. -/
abbrev LatinSquare (n : ℕ) := {L : Fin n → Fin n → Fin n // IsLatin L}

/-- The edges of the complete graph `K_N`: unordered pairs of distinct vertices. -/
abbrev Edge (N : ℕ) := {e : Sym2 (Fin N) // ¬ e.IsDiag}

/-- Two distinct edges with a common vertex get different colours. -/
def IsProper {N : ℕ} (C : Edge N → Fin (N - 1)) : Prop :=
  ∀ e f : Edge N, e ≠ f → (∃ v, v ∈ e.1 ∧ v ∈ f.1) → C e ≠ C f

/-- The finite set of one-factorizations of `K_N`, with named colours. -/
abbrev OneFactorization (N : ℕ) := {C : Edge N → Fin (N - 1) // IsProper C}

noncomputable instance (N : ℕ) : Fintype (OneFactorization N) := Fintype.ofFinite _

/-! ## Theorem 1.1 -/

namespace Full

/-- All line sums in the three directions are `1`. -/
structure Tristochastic {n : ℕ} (w : Fin n → Fin n → Fin n → ℝ) : Prop where
  symbol : ∀ i j, ∑ k, w i j k = 1
  column : ∀ i k, ∑ j, w i j k = 1
  row : ∀ j k, ∑ i, w i j k = 1

/-- `w i j k` is exactly the probability of `L i j = k` for some random Latin square `L`. -/
def Realizable {n : ℕ} (w : Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∃ p : LatinSquare n → ℝ, (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1 ∧
    ∀ i j k, ∑ L with L.1 i j = k, p L = w i j k

/-- For every `c > 0` there is `κ > 0` such that, for `n` large, every tristochastic array with
`c / n ≤ w ≤ κ / log n` is the array of probabilities of a random Latin square. -/
def MainTheorem : Prop :=
  ∀ c > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : Fin n → Fin n → Fin n → ℝ, Tristochastic w →
    (∀ i j k, c / n ≤ w i j k) → (∀ i j k, w i j k ≤ κ / Real.log n) → Realizable w

/-- Entries between `c / n` and `n ^ (-β)`. -/
def PowerTheorem : Prop :=
  ∀ c > (0 : ℝ), ∀ β > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : Fin n → Fin n → Fin n → ℝ, Tristochastic w →
    (∀ i j k, c / n ≤ w i j k) → (∀ i j k, w i j k ≤ (n : ℝ) ^ (-β)) → Realizable w

/-- Entries between `c / n` and `C / n`. -/
def BoundedTheorem : Prop :=
  ∀ c > (0 : ℝ), ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : Fin n → Fin n → Fin n → ℝ, Tristochastic w →
    (∀ i j k, c / n ≤ w i j k) → (∀ i j k, w i j k ≤ C / n) → Realizable w

/-- **Theorem 1.1**, with the abbreviations. -/
theorem mainTheorem : MainTheorem := by
  sorry

/-- **Theorem 1.1** in full. For every `c > 0` there are `κ > 0` and `n₀` such that, for `n ≥ n₀`, every `n × n × n` array
with line sums `1` and entries between `c / n` and `κ / log n` is exactly the array of probabilities `P(L i j = k)` of a
random Latin square. -/
theorem latin_marginals_interior (c : ℝ) (hc : 0 < c) : ∃ κ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ w : Fin n → Fin n → Fin n → ℝ,
      (∀ i j, ∑ k, w i j k = 1) → (∀ i k, ∑ j, w i j k = 1) → (∀ j k, ∑ i, w i j k = 1) →
      (∀ i j k, c / n ≤ w i j k) → (∀ i j k, w i j k ≤ κ / Real.log n) →
      ∃ p : LatinSquare n → ℝ, (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1 ∧ ∀ i j k, ∑ L with L.1 i j = k, p L = w i j k := by
  sorry

/-- Upper bound `n ^ (-β)`. -/
theorem powerTheorem : PowerTheorem := by
  sorry

/-- Upper bound `C / n`. -/
theorem boundedTheorem : BoundedTheorem := by
  sorry

end Full

/-! ## Theorem 1.4 -/

namespace Factor

/-- The two families of sums of a weight on (edge, colour) pairs. -/
structure Admissible {N : ℕ} (w : Edge N → Fin (N - 1) → ℝ) : Prop where
  edge : ∀ e, ∑ c, w e c = 1
  vertex : ∀ v c, ∑ e with v ∈ e.1, w e c = 1

/-- `w e c` is exactly the probability that `e` has the colour `c`, for some random one-factorization. -/
def Realizable {N : ℕ} (w : Edge N → Fin (N - 1) → ℝ) : Prop :=
  ∃ p : OneFactorization N → ℝ, (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧ ∀ e c, ∑ C with C.1 e = c, p C = w e c

/-- For every `c > 0` there is `κ > 0` such that, for `N` even and large, every admissible weight with
`c / N ≤ w ≤ κ / log N` is the array of probabilities of a random one-factorization of `K_N`. -/
def FactorMainTheorem : Prop :=
  ∀ c > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ w : Edge N → Fin (N - 1) → ℝ, Admissible w →
    (∀ e j, c / N ≤ w e j) → (∀ e j, w e j ≤ κ / Real.log N) → Realizable w

/-- **Theorem 1.4**, with the abbreviations. -/
theorem factorMainTheorem : FactorMainTheorem := by
  sorry

/-- **Theorem 1.4** in full. For every `c > 0` there are `κ > 0` and `N₀` such that, for `N ≥ N₀` even, every weight on the
pairs (edge of `K_N`, colour) with sum `1` at each edge, sum `1` at each vertex for each colour, and entries between
`c / N` and `κ / log N`, is exactly the array of probabilities `P(C e = j)` of a random one-factorization of `K_N`. -/
theorem factorization_marginals_interior (c : ℝ) (hc : 0 < c) : ∃ κ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∀ w : Edge N → Fin (N - 1) → ℝ, (∀ e, ∑ j, w e j = 1) → (∀ v j, ∑ e with v ∈ e.1, w e j = 1) →
      (∀ e j, c / N ≤ w e j) → (∀ e j, w e j ≤ κ / Real.log N) →
      ∃ p : OneFactorization N → ℝ, (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧ ∀ e j, ∑ C with C.1 e = j, p C = w e j := by
  sorry

end Factor

/-! ## Theorem 1.8 -/

open Finset

/-- **Theorem 1.8(a)**: Latin squares of even order, arrays within `1/(8n)` of the constant array. -/
theorem latin_marginals {n : ℕ} (hn : Even n) (w : Fin n → Fin n → Fin n → ℝ)
    (hsym : ∀ i j, ∑ k, w i j k = 1) (hcol : ∀ i k, ∑ j, w i j k = 1)
    (hrow : ∀ j k, ∑ i, w i j k = 1)
    (hw : ∀ i j k, |w i j k - 1 / n| ≤ 1 / (8 * n)) :
    ∃ p : LatinSquare n → ℝ, (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1 ∧
      ∀ i j k, ∑ L with L.1 i j = k, p L = w i j k := by
  sorry

/-- The same theorem with the bound `n² / (8 (n-1)³)`. For `n = 2` this is `1/2`. -/
theorem latin_marginals_radius {n : ℕ} (hn : Even n) (w : Fin n → Fin n → Fin n → ℝ)
    (hsym : ∀ i j, ∑ k, w i j k = 1) (hcol : ∀ i k, ∑ j, w i j k = 1)
    (hrow : ∀ j k, ∑ i, w i j k = 1)
    (hw : ∀ i j k, |w i j k - 1 / n| ≤ (n : ℝ) ^ 2 / (8 * ((n : ℝ) - 1) ^ 3)) :
    ∃ p : LatinSquare n → ℝ, (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1 ∧
      ∀ i j k, ∑ L with L.1 i j = k, p L = w i j k := by
  sorry

/-- **Theorem 1.8(b)**: one-factorizations of `K_N` for `4 ∣ N`, weights within `1/(8(N-1))` of the constant weight. -/
theorem factorization_marginals {N : ℕ} (hN : 4 ∣ N) (w : Edge N → Fin (N - 1) → ℝ)
    (hedge : ∀ e, ∑ c, w e c = 1) (hvertex : ∀ v c, ∑ e with v ∈ e.1, w e c = 1)
    (hw : ∀ e c, |w e c - 1 / ((N : ℝ) - 1)| ≤ 1 / (8 * ((N : ℝ) - 1))) :
    ∃ p : OneFactorization N → ℝ, (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧
      ∀ e c, ∑ C with C.1 e = c, p C = w e c := by
  sorry

/-- The same theorem with the bound `1 / (8 (N-3))`. -/
theorem factorization_marginals_radius {N : ℕ} (hN : 4 ∣ N) (w : Edge N → Fin (N - 1) → ℝ)
    (hedge : ∀ e, ∑ c, w e c = 1) (hvertex : ∀ v c, ∑ e with v ∈ e.1, w e c = 1)
    (hw : ∀ e c, |w e c - 1 / ((N : ℝ) - 1)| ≤ 1 / (8 * ((N : ℝ) - 3))) :
    ∃ p : OneFactorization N → ℝ, (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧
      ∀ e c, ∑ C with C.1 e = c, p C = w e c := by
  sorry

end Marginals
