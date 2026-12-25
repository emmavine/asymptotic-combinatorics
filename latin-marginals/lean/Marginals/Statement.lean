module

public import Mathlib

@[expose] public section

/-!
# Marginals of random Latin squares: the definitions and the statements

* A Latin square of order `n` is an array `L : Fin n → Fin n → Fin n` whose rows and columns are bijections. The cells of a
  given symbol then form a permutation (`IsLatin.symbol` in `Marginals/Checks.lean`).
* A one-factorization of `K_N` is a proper colouring of the edges of `K_N` with `N - 1` colours. Each colour class is then a
  perfect matching (`IsProper.perfect` in `Marginals/Checks.lean`).
* A random Latin square is a function `p ≥ 0` of sum `1` on the finite set of Latin squares. The probability of `L i j = k` is
  the sum of `p L` over the squares with `L i j = k`. The same for a random one-factorization.

This file uses Mathlib only. `Challenge.lean` contains the same definitions.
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

end Full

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

end Factor

end Marginals
