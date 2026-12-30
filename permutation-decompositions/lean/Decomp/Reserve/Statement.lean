module

public import Decomp.Extract.Host

@[expose] public section

/-!
# The absorbing reserve (Theorem 4.4 of the article): statement

A reserve is an oriented subgraph `R` of the host, with all in- and out-degrees equal to `r` (it is the union of the graphs `D` and `D⁻` of the article,
`r = h + b`). For every balanced orientation `Q`, of degree `q`, of a subgraph of the rest of the host, the arcs of `Q ∪ R` decompose into `q + r`
Hamilton circuits.
-/

namespace Decomp.Reserve

open Finset Realization Decomp.Sector Decomp.Extract

variable {V : Type}

/-- `Q` is an oriented subgraph of `G` with all in- and out-degrees equal to `q`. -/
structure Balanced (G : SimpleGraph V) (q : ℕ) (Q : V → V → Prop) : Prop where
  sub : ∀ x y, Q x y → G.Adj x y
  anti : ∀ x y, Q x y → ¬ Q y x
  out : ∀ x, {y | Q x y}.ncard = q
  inn : ∀ y, {x | Q x y}.ncard = q

/-- The graph `G` without the edges of `R`. -/
def without (G : SimpleGraph V) (R : V → V → Prop) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ R x y ∧ ¬ R y x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- **The absorption property** of the reserve `R`. -/
def Absorbs (G : SimpleGraph V) (r q : ℕ) (R : V → V → Prop) : Prop :=
  ∀ Q, Balanced (without G R) q Q → ∃ σ : Fin (q + r) → Equiv.Perm V, (∀ c, Decomp.IsCircuit (σ c)) ∧ (∀ x, Function.Injective fun c => σ c x) ∧
    ∀ x y, (∃ c, σ c x = y) ↔ Q x y ∨ R x y

/-- **The theorem on the reserve**, for the hosts of `HostCriterion`, at the scale `d`. The exponents of the sector of the remaining graph do not
depend on `δ`, which bounds the number of cycles that will be removed; `n₁` is any threshold for the degree. -/
def ReserveTheorem : Prop :=
  ∀ a B A ρ : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ A → 0 < ρ → ∃ a' B' D' F' : ℝ, 0 < a' ∧ 0 ≤ B' ∧ 0 < D' ∧ 0 ≤ F' ∧
    ∀ δ : ℝ, 0 < δ → ∀ nn : ℕ → ℕ, ∃ nn' : ℕ → ℕ, ∀ n₁ : ℕ, ∃ N₀ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), N₀ ≤ Fintype.card V →
        IsHost a B A nn (scale V) G d I J → (∃ ν, PatternLaw a A ρ (scale V) G d I J ν) →
        ∃ (q r d₀ : ℕ) (R : V → V → Prop), n₁ ≤ d ∧ d = 2 * r + d₀ ∧ 2 * q + 1 ≤ d₀ ∧ 0 < q ∧ (d₀ : ℝ) * (d : ℝ) ^ (-δ) ≤ 2 * q ∧
          Balanced G r R ∧ IsSector a' B' D' F' nn' d (hostBlk (without G R) d₀ I J) ∧ Absorbs G r q R

end Decomp.Reserve
