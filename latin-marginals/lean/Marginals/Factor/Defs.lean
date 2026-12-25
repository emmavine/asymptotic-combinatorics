module

public import Marginals.Full.Common
public import Marginals.Full.Draw
public import Marginals.Full.Lines
public import Marginals.OneFactorizations

@[expose] public section

/-!
# The interior region for one-factorizations of `K_N`: vocabulary of the proof

The theorem is `FactorMainTheorem` (`Marginals/Statement.lean`).  Outline of the proof: `PROOF_ONE_FACTORIZATIONS.md`.

The vertices are `Fin h × Bool`, `N = 2 h`; the two sides are the values of the Boolean, and `(i, false)`, `(i, true)` are
*twins*.  A colour is known by its rank `j < 2 h - 1`; `σ j` is the perfect matching of rank `j`, as an involution without fixed
point.  Functions of an edge and a colour are written `Y x u j`, symmetric in `x, u`.
-/

namespace Marginals.Factor
open Finset Marginals.Full

/-! ## Partial one-factorizations -/

/-- The vertices of `K_N`, `N = 2 h`. -/
abbrev Vtx (h : ℕ) := Fin h × Bool

variable {h : ℕ}

/-- A perfect matching, as an involution without fixed point. -/
def IsMatching (τ : Equiv.Perm (Vtx h)) : Prop := ∀ x, τ x ≠ x ∧ τ (τ x) = x

/-- `x u` is an edge without colour of rank `< k`. -/
def Free (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) (x u : Vtx h) : Prop := x ≠ u ∧ ∀ j < k, σ j x ≠ u

instance (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) (x u : Vtx h) : Decidable (Free σ k x u) := by
  unfold Free; infer_instance

/-- The first `k` colours are disjoint perfect matchings. -/
def Compatible (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) : Prop := ∀ i < k, IsMatching (σ i) ∧ ∀ x, Free σ i x (σ i x)

/-! ## Weights -/

/-- Target probability that an edge is left to the last colours: `γ` inside a side, `β` across. -/
def target (γ β : ℝ) (x u : Vtx h) : ℝ := if x.2 = u.2 then γ else β

/-- A weight for all colours: `2 h - 1` ranks, entries in `[a / (2 h), ω]`. -/
structure Base (a ω : ℝ) (Y : Vtx h → Vtx h → ℕ → ℝ) : Prop where
  symm : ∀ x u j, Y x u j = Y u x j
  diag : ∀ x j, Y x x j = 0
  lower : ∀ x u, x ≠ u → ∀ j < 2 * h - 1, a / (2 * h : ℕ) ≤ Y x u j
  upper : ∀ x u, ∀ j < 2 * h - 1, Y x u j ≤ ω
  cell : ∀ x u, x ≠ u → ∑ j ∈ range (2 * h - 1), Y x u j = 1
  row : ∀ x, ∀ j < 2 * h - 1, ∑ u, Y x u j = 1

/-- A weight for the first `m` colours, with total `1 - t x u` on the edge `x u`. -/
structure Weight (a ω : ℝ) (m : ℕ) (t : Vtx h → Vtx h → ℝ) (Y : Vtx h → Vtx h → ℕ → ℝ) : Prop where
  symm : ∀ x u j, Y x u j = Y u x j
  diag : ∀ x j, Y x x j = 0
  lower : ∀ x u, x ≠ u → ∀ j < m, a / (2 * h : ℕ) ≤ Y x u j
  upper : ∀ x u, ∀ j < m, Y x u j ≤ ω
  cell : ∀ x u, x ≠ u → ∑ j ∈ range m, Y x u j = 1 - t x u
  row : ∀ x, ∀ j < m, ∑ u, Y x u j = 1

/-- The modified weight: the mass of the last colours is replaced by the target, uniformly over the first `m` colours. -/
noncomputable def shifted (Y : Vtx h → Vtx h → ℕ → ℝ) (m : ℕ) (t : Vtx h → Vtx h → ℝ) (x u : Vtx h) (j : ℕ) : ℝ :=
  if x = u then 0 else Y x u j + (∑ i ∈ Ico m (2 * h - 1), Y x u i - t x u) / m

section process
variable (Y : Vtx h → Vtx h → ℕ → ℝ) (t : Vtx h → Vtx h → ℝ) (m : ℕ) (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ)

/-- `A_k(x,u)`: probability, up to the corrections, that the edge is still free at time `k`. -/
def tail (x u : Vtx h) : ℝ := t x u + ∑ j ∈ Ico k m, Y x u j

/-- `1 / A_k` on the free edges, `0` elsewhere. -/
noncomputable def dens (x u : Vtx h) : ℝ := if Free σ k x u then 1 / tail Y t m k x u else 0

/-- Linear statistic at the vertex `x`, with weight `W` on the other end. -/
noncomputable def lineSum (W : Vtx h → ℝ) (x : Vtx h) : ℝ := ∑ u, W u * dens Y t m σ k x u

/-- Weighted number of common free neighbours of `x, x'` in the side `b`. -/
noncomputable def coDeg (b : Bool) (x x' : Vtx h) : ℝ :=
  ∑ u with u.2 = b, dens Y t m σ k x u * dens Y t m σ k x' u

end process

/-- Weight `1 / h` on the side of `x`. -/
noncomputable def sideWeight (x u : Vtx h) : ℝ := if u.2 = x.2 then 1 / h else 0

/-! ## Constants -/

/-- `b`: size of the blocks; `q`: number of last colours; `m`: number of colours of the sequential phase; `Δ`: maximal degree
inside the sides at the end; `R`: capacity of a class; `T`: number of classes; `κ`: common neighbours; `t`: exponent used for the
choice of the last colours. -/
structure Setup where
  P : Pars
  b : ℕ
  q : ℕ
  m : ℕ
  Δ : ℕ
  R : ℕ
  T : ℕ
  κ : ℕ
  γ : ℝ
  β : ℝ
  t : ℝ

/-- The inequalities used in the proof, for weights with entries in `[a₀ / (2 h), ω₀]`. -/
structure Setup.Valid (S : Setup) (h : ℕ) (a₀ ω₀ : ℝ) : Prop where
  pars : S.P.Valid (2 * h)
  h_ge : 16 ≤ h
  b_pos : 0 < S.b
  q_pos : 0 < S.q
  m_pos : 0 < S.m
  blocks : S.q * S.b ≤ 2 * h - 1
  total : S.m + S.q + 1 = 2 * h
  m_le : S.m ≤ S.P.m
  gamma_pos : 0 < S.γ
  gamma_le : S.γ ≤ S.β
  beta_le : S.β ≤ 3 / S.b
  beta_eq : ((h : ℝ) - 1) * S.γ + h * S.β = S.q
  t_pos : 0 < S.t
  t_le : S.t * ω₀ ≤ 1
  t_ge : ((2 * h : ℕ) : ℝ) ^ 2 * Real.exp (-(S.t / S.b)) < 1 / 2
  low : S.P.a / (2 * h : ℕ) + 3 / (S.b * S.m) ≤ a₀ / (2 * h : ℕ)
  up : ω₀ + 3 / (S.b * S.m) ≤ S.P.ω
  side : 1 / (h : ℝ) ≤ S.P.ω
  s_le : S.P.s ≤ S.γ
  corr_ge : 2304 / S.γ ^ 4 + 1 ≤ 18 / (S.P.ε * S.P.s ^ 2)
  cost : 2 / S.b * (1 + S.β / S.q * ((2 * h : ℕ) / a₀)) + 3 / (S.b * S.m) * ((2 * h : ℕ) / a₀) ≤ 1 / 10
  delta_ge : 3 / 2 * S.γ * h ≤ S.Δ
  kappa_le : (S.κ : ℝ) ≤ S.β ^ 2 * h / 4
  R_pos : 0 < S.R
  T_ge : 8 * S.Δ * S.R + h * S.Δ < 2 * S.T * S.R
  q_ge : S.T + S.Δ + 2 * S.R < S.q
  kappa_ge : 2 * S.T + 4 * S.R + S.Δ < S.κ

/-- The target function of a set-up. -/
def Setup.tgt (S : Setup) (x u : Vtx h) : ℝ := target S.γ S.β x u

/-- Good state at time `k`. -/
structure Good (S : Setup) (Y : Vtx h → Vtx h → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) : Prop where
  compatible : Compatible σ k
  row : ∀ x, ∀ c < S.m, |lineSum Y S.tgt S.m σ k (fun u => Y x u c) x - 1| ≤ S.P.env (2 * h) k
  side : ∀ x, lineSum Y S.tgt S.m σ k (sideWeight x) x - 1 ≤ S.P.env (2 * h) k
  codeg : ∀ b x x', x ≠ x' → (h : ℝ) / 4 ≤ coDeg Y S.tgt S.m σ k b x x'

/-! ## One draw -/

/-- `p` is a law on the perfect matchings made of free edges, whose marginals are `Y(·,·,k) h_k + f`, with `|f| ≤ δ / N`. -/
structure IsDraw (S : Setup) (Y : Vtx h → Vtx h → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) (δ : ℝ)
    (f : Vtx h → Vtx h → ℝ) (p : Equiv.Perm (Vtx h) → ℝ) : Prop where
  nonneg : ∀ τ, 0 ≤ p τ
  total : ∑ τ, p τ = 1
  matching : ∀ τ, p τ ≠ 0 → IsMatching τ ∧ ∀ x, Free σ k x (τ x)
  marginal : ∀ x u, ∑ τ with τ x = u, p τ = Y x u k * dens Y S.tgt S.m σ k x u + f x u
  small : ∀ x u, |f x u| ≤ δ / (2 * h : ℕ)
  support : ∀ x u, ¬ Free σ k x u → f x u = 0

/-! ## The potential -/

/-- Compensator of the variance of a linear statistic, from time `k` on. -/
noncomputable def lineVar (S : Setup) (Y : Vtx h → Vtx h → ℕ → ℝ) (k : ℕ) (W : Vtx h → ℝ) (x : Vtx h) : ℝ :=
  10 / S.P.s ^ 3 * ∑ u, tail Y S.tgt S.m k x u * W u ^ 2 +
    6 * S.P.φ * S.P.ω * (((2 * h : ℕ) : ℝ) - k) / (S.P.s * (2 * h : ℕ))

/-- `e = 1` or `e = -1`: deviation above or below. -/
noncomputable def linePot (S : Setup) (Y : Vtx h → Vtx h → ℕ → ℝ) (e : ℝ) (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ)
    (W : Vtx h → ℝ) (x : Vtx h) : ℝ :=
  Real.exp (S.P.L * (e * (lineSum Y S.tgt S.m σ k W x - 1) - S.P.env (2 * h) k) + S.P.L ^ 2 * lineVar S Y k W x)

noncomputable def coPot (S : Setup) (Y : Vtx h → Vtx h → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) (b : Bool)
    (x x' : Vtx h) : ℝ :=
  Real.exp (S.P.L * (1 / 8 - coDeg Y S.tgt S.m σ k b x x' / (2 * h : ℕ)) + (((2 * h : ℕ) : ℝ) - k) * coStep S.P (2 * h))

/-- The potential: if it is at most `1`, the state is good. -/
noncomputable def pot (S : Setup) (Y : Vtx h → Vtx h → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) : ℝ :=
  (∑ x, ∑ c ∈ range S.m, (linePot S Y 1 σ k (fun u => Y x u c) x + linePot S Y (-1) σ k (fun u => Y x u c) x)) +
  (∑ x, linePot S Y 1 σ k (sideWeight x) x) +
  ∑ b, ∑ x, ∑ x', if x ≠ x' then coPot S Y σ k b x x' else 0

/-! ## The value of a linear form -/

/-- `∑ |l| Y` over the first `n` colours (ordered pairs of vertices). -/
def mass (l Y : Vtx h → Vtx h → ℕ → ℝ) (n : ℕ) : ℝ := ∑ x, ∑ u, ∑ j ∈ range n, |l x u j| * Y x u j

/-- Cost of the last colours. -/
noncomputable def lastCost (S : Setup) (l : Vtx h → Vtx h → ℕ → ℝ) : ℝ :=
  ∑ x, ∑ u, (∑ j ∈ Ico S.m (2 * h - 1), |l x u j|) * S.tgt x u / S.q

/-- Coefficient of `h_k(x,u)` in the value. -/
noncomputable def coef (S : Setup) (l Y : Vtx h → Vtx h → ℕ → ℝ) (k : ℕ) (x u : Vtx h) : ℝ :=
  ∑ j ∈ Ico k S.m, l x u j * Y x u j - (∑ j ∈ Ico S.m (2 * h - 1), |l x u j|) * S.tgt x u / S.q

/-- Value at time `k`. -/
noncomputable def value (S : Setup) (l Y : Vtx h → Vtx h → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) : ℝ :=
  (∑ j ∈ range k, ∑ x, l x (σ j x) j) + ∑ x, ∑ u, coef S l Y k x u * dens Y S.tgt S.m σ k x u

end Marginals.Factor
