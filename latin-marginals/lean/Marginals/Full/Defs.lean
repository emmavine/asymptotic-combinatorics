module

public import Marginals.LatinSquares

@[expose] public section

/-!
# The whole interior region for Latin squares: vocabulary of the proof

The construction treats the symbols one after the other; "time" `j < n` is the rank of a symbol.  `σ j` is the permutation
row ↦ column of the cells which receive the symbol of rank `j`. See Section 3 of the article.
-/

namespace Marginals.Full
open Finset

/-! ## Partial squares -/

variable {n : ℕ}

/-- The cell `(x, u)` has not received a symbol of rank `< k`. -/
def Free (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) (x u : Fin n) : Prop := ∀ j < k, σ j x ≠ u

instance (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) (x u : Fin n) : Decidable (Free σ k x u) := by
  unfold Free; infer_instance

/-- The first `k` permutations use pairwise different cells. -/
def Compatible (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) : Prop := ∀ i < k, ∀ x, Free σ i x (σ i x)

/-! ## Weights indexed by the rank of the symbol -/

/-- Names of the symbols: rank `j` is the symbol `ρ j`. -/
def timed (ρ : Equiv.Perm (Fin n)) (Y : Fin n → Fin n → Fin n → ℝ) : Fin n → Fin n → ℕ → ℝ :=
  fun x u j => if h : j < n then Y x u (ρ ⟨j, h⟩) else 0

/-- Tristochastic weights with entries in `[a / n, ω]`. -/
structure Weight (a ω : ℝ) (Y : Fin n → Fin n → ℕ → ℝ) : Prop where
  lower : ∀ x u, ∀ j < n, a / n ≤ Y x u j
  upper : ∀ x u, ∀ j < n, Y x u j ≤ ω
  cell : ∀ x u, ∑ j ∈ range n, Y x u j = 1
  row : ∀ x, ∀ j < n, ∑ u, Y x u j = 1
  col : ∀ u, ∀ j < n, ∑ x, Y x u j = 1

/-- `A_k(x,u)`: mass of the symbols of rank `≥ k`. -/
def tail (Y : Fin n → Fin n → ℕ → ℝ) (k : ℕ) (x u : Fin n) : ℝ := ∑ j ∈ Ico k n, Y x u j

/-- `h_k(x,u) = 1 / A_k(x,u)` on the free cells, `0` elsewhere. -/
noncomputable def dens (Y : Fin n → Fin n → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) (x u : Fin n) : ℝ :=
  if Free σ k x u then 1 / tail Y k x u else 0

noncomputable def rowSum (Y : Fin n → Fin n → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) (c : ℕ) : ℝ :=
  ∑ u, Y x u c * dens Y σ k x u

noncomputable def colSum (Y : Fin n → Fin n → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) (u : Fin n) (c : ℕ) : ℝ :=
  ∑ x, Y x u c * dens Y σ k x u

/-- Weighted number of common free columns of two rows. -/
noncomputable def coDeg (Y : Fin n → Fin n → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) (x x' : Fin n) : ℝ :=
  ∑ u, dens Y σ k x u * dens Y σ k x' u

/-! ## Constants -/

/-- `m`: number of symbols treated by the sequential construction; `n - m` symbols are left to the completion. -/
structure Pars where
  a : ℝ
  ε : ℝ
  θ : ℝ
  K : ℝ
  φ : ℝ
  L : ℝ
  ω : ℝ
  m : ℕ

namespace Pars

/-- Lower bound of `A_k` for `k ≤ m`. -/
def s (P : Pars) : ℝ := P.ε * P.a

/-- Allowed deviation of the line sums at time `k`. -/
noncomputable def env (P : Pars) (n k : ℕ) : ℝ := P.θ * (1 + P.K / n) ^ k

/-- `n` times the size of the correction at time `k`. -/
noncomputable def corr (P : Pars) (n k : ℕ) : ℝ := 18 * P.env n k / (P.ε * P.s ^ 2)

/-- The inequalities between constants used in the proof. -/
structure Valid (P : Pars) (n : ℕ) : Prop where
  a_pos : 0 < P.a
  a_le : P.a ≤ 1 / 2
  eps_pos : 0 < P.ε
  eps_le : P.ε ≤ 1 / 2
  m_lt : P.m < n
  rest_ge : P.ε * n ≤ (n : ℝ) - P.m
  rest_le : ((n : ℝ) - P.m) / n * (1 + 1 / P.a) + 1 / n ≤ 1 / 10
  theta_pos : 0 < P.θ
  theta_le : P.θ ≤ 1 / 2
  K_ge : 54 / (P.ε * P.s ^ 2) ≤ P.K
  phi_ge : 18 * (P.θ * Real.exp P.K) / (P.ε * P.s ^ 2) ≤ P.φ
  phi_le_a : P.φ ≤ P.a
  phi_le_s : P.φ ≤ P.s ^ 2 / 100
  L_pos : 0 < P.L
  omega_nonneg : 0 ≤ P.ω
  omega_le : 32 * P.L * P.ω ≤ P.θ * P.s ^ 3
  omega_half : P.ω ≤ P.s / 2
  codeg_le : 4 * P.ω / P.s ^ 4 + 8 * P.φ / P.s ^ 2 + 144 * P.L / (P.s ^ 4 * n) ≤ 1 / 4
  L_le : 12 * P.L ≤ P.s ^ 2 * n
  n_large : 2 / P.s + 2 ≤ n / P.a
  start_small : 4 * n / P.a * (5 * n ^ 2 * Real.exp (-(P.L * P.θ / 2))) ≤ 1 / 20

end Pars

/-- Good state: line sums close to `1`, many common free columns. -/
structure Good (P : Pars) (Y : Fin n → Fin n → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) : Prop where
  compatible : Compatible σ k
  row : ∀ x, ∀ c < n, |rowSum Y σ k x c - 1| ≤ P.env n k
  col : ∀ u, ∀ c < n, |colSum Y σ k u c - 1| ≤ P.env n k
  codeg : ∀ x x', x ≠ x' → (n : ℝ) / 2 ≤ coDeg Y σ k x x'

/-! ## One draw -/

/-- `p` is a law on the permutations supported in the free cells, whose marginals are `Y(·,·,k) h_k + f`, with a
correction `f` at most `δ / n`. -/
structure IsDraw (Y : Fin n → Fin n → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) (δ : ℝ)
    (f : Fin n → Fin n → ℝ) (p : Equiv.Perm (Fin n) → ℝ) : Prop where
  nonneg : ∀ τ, 0 ≤ p τ
  total : ∑ τ, p τ = 1
  free : ∀ τ, p τ ≠ 0 → ∀ x, Free σ k x (τ x)
  marginal : ∀ x u, ∑ τ with τ x = u, p τ = Y x u k * dens Y σ k x u + f x u
  small : ∀ x u, |f x u| ≤ δ / n
  support : ∀ x u, ¬ Free σ k x u → f x u = 0

/-! ## The potential -/

/-- Compensator of the variance of a row statistic, from time `k` on. -/
noncomputable def rowVar (P : Pars) (Y : Fin n → Fin n → ℕ → ℝ) (k : ℕ) (x : Fin n) (c : ℕ) : ℝ :=
  10 / P.s ^ 3 * ∑ u, tail Y k x u * Y x u c ^ 2 + 6 * P.φ * P.ω * ((n : ℝ) - k) / (P.s * n)

noncomputable def colVar (P : Pars) (Y : Fin n → Fin n → ℕ → ℝ) (k : ℕ) (u : Fin n) (c : ℕ) : ℝ :=
  10 / P.s ^ 3 * ∑ x, tail Y k x u * Y x u c ^ 2 + 6 * P.φ * P.ω * ((n : ℝ) - k) / (P.s * n)

/-- `e = 1` or `e = -1`: deviation above or below. -/
noncomputable def rowPot (P : Pars) (Y : Fin n → Fin n → ℕ → ℝ) (e : ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ)
    (x : Fin n) (c : ℕ) : ℝ :=
  Real.exp (P.L * (e * (rowSum Y σ k x c - 1) - P.env n k) + P.L ^ 2 * rowVar P Y k x c)

noncomputable def colPot (P : Pars) (Y : Fin n → Fin n → ℕ → ℝ) (e : ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ)
    (u : Fin n) (c : ℕ) : ℝ :=
  Real.exp (P.L * (e * (colSum Y σ k u c - 1) - P.env n k) + P.L ^ 2 * colVar P Y k u c)

/-- Compensator, per step, of the codegree statistic. -/
noncomputable def coStep (P : Pars) (n : ℕ) : ℝ :=
  P.L * (4 * P.ω / P.s ^ 4 + 8 * P.φ / P.s ^ 2) / n + 144 * P.L ^ 2 / (P.s ^ 4 * n ^ 2)

noncomputable def coPot (P : Pars) (Y : Fin n → Fin n → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ)
    (x x' : Fin n) : ℝ :=
  Real.exp (P.L * (1 / 2 - coDeg Y σ k x x' / n) + ((n : ℝ) - k) * coStep P n)

/-- The potential: if it is at most `1`, the state is good. -/
noncomputable def pot (P : Pars) (Y : Fin n → Fin n → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  (∑ x, ∑ c ∈ range n, (rowPot P Y 1 σ k x c + rowPot P Y (-1) σ k x c)) +
  (∑ u, ∑ c ∈ range n, (colPot P Y 1 σ k u c + colPot P Y (-1) σ k u c)) +
  ∑ x, ∑ x', if x ≠ x' then coPot P Y σ k x x' else 0

/-! ## The value of a linear form -/

/-- `∑ |l| Y`, the size of the linear form `l`. -/
def mass (l Y : Fin n → Fin n → ℕ → ℝ) : ℝ := ∑ x, ∑ u, ∑ j ∈ range n, |l x u j| * Y x u j

/-- Part of `mass` carried by the last symbols. -/
def lastMass (l Y : Fin n → Fin n → ℕ → ℝ) (m : ℕ) : ℝ := ∑ x, ∑ u, ∑ j ∈ Ico m n, |l x u j| * Y x u j

/-- Cost of the completion by the last symbols. -/
noncomputable def lastCost (l Y : Fin n → Fin n → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ x, ∑ u, (∑ j ∈ Ico m n, |l x u j|) * tail Y m x u / ((n : ℝ) - m)

/-- Coefficient of `h_k(x,u)` in the value. -/
noncomputable def coef (l Y : Fin n → Fin n → ℕ → ℝ) (m k : ℕ) (x u : Fin n) : ℝ :=
  ∑ j ∈ Ico k m, l x u j * Y x u j - (∑ j ∈ Ico m n, |l x u j|) * tail Y m x u / ((n : ℝ) - m)

/-- Value at time `k`: what the first `k` permutations have given, plus the expected value of the others, minus the cost
of the completion. -/
noncomputable def value (l Y : Fin n → Fin n → ℕ → ℝ) (m : ℕ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  (∑ j ∈ range k, ∑ x, l x (σ j x) j) + ∑ x, ∑ u, coef l Y m k x u * dens Y σ k x u

end Marginals.Full
