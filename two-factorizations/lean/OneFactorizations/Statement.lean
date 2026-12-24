module

public import Mathlib

@[expose] public section

/-!
# The statement

With `N = 2n` and `d = N - 1`, the number of ordered one-factorizations of the complete graph on `N` labelled vertices is
asymptotic to `2^(n-1) * exp (n/2 - 2/3) * (d!^2 / d^d)^n`.
-/

namespace OneFactorizations

open Filter

/-- A perfect matching of the complete graph on `V`, encoded as the permutation which exchanges the
two ends of every edge: a fixed point free involution. -/
def IsMatching {V : Type*} (σ : Equiv.Perm V) : Prop :=
  (∀ v, σ v ≠ v) ∧ ∀ v, σ (σ v) = v

/-- An ordered one-factorization of the complete graph on `Fin N`: `N - 1` perfect matchings
(the colours) such that every pair of distinct vertices is matched by exactly one of them. -/
def IsOneFactorization {N : ℕ} (F : Fin (N - 1) → Equiv.Perm (Fin N)) : Prop :=
  (∀ i, IsMatching (F i)) ∧ ∀ u v : Fin N, u ≠ v → ∃! i, F i u = v

/-- The number of ordered one-factorizations of `K_N`. -/
noncomputable def numOneFactorizations (N : ℕ) : ℕ :=
  Nat.card {F : Fin (N - 1) → Equiv.Perm (Fin N) // IsOneFactorization F}

/-- The claimed equivalent `2^(n-1) e^(n/2 - 2/3) (d!^2 / d^d)^n` with `d = 2n - 1`. -/
noncomputable def mainTerm (n : ℕ) : ℝ :=
  2 ^ (n - 1) * Real.exp ((n : ℝ) / 2 - 2 / 3) *
    (((2 * n - 1).factorial : ℝ) ^ 2 / ((2 * n - 1 : ℕ) : ℝ) ^ (2 * n - 1)) ^ n

/-- **The statement to be proved**: `#OneFactorizations(K_{2n}) ∼ mainTerm n`. -/
def MainTheorem : Prop :=
  Asymptotics.IsEquivalent atTop (fun n => (numOneFactorizations (2 * n) : ℝ)) mainTerm

theorem mainTerm_pos {n : ℕ} (hn : 0 < n) : 0 < mainTerm n := by
  have h : 0 < 2 * n - 1 := by omega
  unfold mainTerm
  have h1 : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast h
  have h2 : (0 : ℝ) < ((2 * n - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  positivity

/-- The statement says that the ratio tends to one. -/
theorem mainTheorem_iff_tendsto :
    MainTheorem ↔
      Tendsto (fun n => (numOneFactorizations (2 * n) : ℝ) / mainTerm n) atTop (nhds 1) := by
  refine Asymptotics.isEquivalent_iff_tendsto_one ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (mainTerm_pos hn).ne'

end OneFactorizations
