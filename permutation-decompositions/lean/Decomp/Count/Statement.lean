module

public import Decomp.Host

@[expose] public section

/-!
# The number of exact Hamilton decompositions: definitions and statements

A decomposition is a pair `(S, M)`: a *set* `S` of `⌊d / 2⌋` Hamilton cycles, each given by its graph on the labelled vertices, and the matching `M`.
So the cycles have neither an order nor an orientation. `numDec G d` is the number of these pairs.
-/

namespace Decomp.Count

open Decomp

variable {V : Type}

/-- The edges of `G` are partitioned into the cycles of the set `S`, `⌊d / 2⌋` in number, and the matching `M`. -/
structure IsDec (G : SimpleGraph V) (d : ℕ) (S : Set (SimpleGraph V)) (M : SimpleGraph V) : Prop where
  hamilton : ∀ C ∈ S, IsHamiltonCycle C
  card : S.ncard = d / 2
  matching_odd : Odd d → IsPerfectMatching M
  matching_even : Even d → M = ⊥
  /-- every edge of `G` is in one of the parts, and conversely -/
  cover : ∀ x y, G.Adj x y ↔ (∃ C ∈ S, C.Adj x y) ∨ M.Adj x y
  /-- no edge is in two parts -/
  cycles_disjoint : ∀ C ∈ S, ∀ C' ∈ S, ∀ x y, C.Adj x y → C'.Adj x y → C = C'
  matching_disjoint : ∀ C ∈ S, ∀ x y, C.Adj x y → ¬ M.Adj x y

/-- The set of the exact Hamilton decompositions. -/
def decSet (G : SimpleGraph V) (d : ℕ) : Set (Set (SimpleGraph V) × SimpleGraph V) := {p | IsDec G d p.1 p.2}

/-- **The number of exact Hamilton decompositions** of a `d`-regular graph `G`: no order, no orientation, labelled vertices. -/
noncomputable def numDec (G : SimpleGraph V) (d : ℕ) : ℕ := (decSet G d).ncard

/-- There are decompositions, and `|log D(G) - (N d / 2) (log d - 2)| ≤ ε N d`. -/
def CountEstimate (G : SimpleGraph V) (d : ℕ) (ε : ℝ) : Prop :=
  0 < numDec G d ∧ |Real.log (numDec G d) - Nat.card V * d / 2 * (Real.log d - 2)| ≤ ε * (Nat.card V * d)

/-- **The criterion with the count.** The hypotheses are those of `HostCriterion`. -/
def HostCounting : Prop :=
  ∀ a B A ρ : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ A → 0 < ρ → ∀ nn : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), N₀ ≤ Fintype.card V →
      IsHost a B A nn (scale V) G d I J → (∃ ν, PatternLaw a A ρ (scale V) G d I J ν) → CountEstimate G d ε

/-- The count for the odd graphs. -/
def OddGraphCounting : Prop := ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, CountEstimate (oddGraph k) (k + 1) ε

/-- The count for the middle levels. -/
def MiddleLevelsCounting : Prop := ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, CountEstimate (middleLevels k) (k + 1) ε

/-- The count for the generalized Johnson graphs of polynomial degree and their bipartite double covers, uniformly in `k` and `s`. -/
def JohnsonCounting (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, 1 ≤ s → s ≤ k → 2 * k ≤ v → ¬ (v = 2 * k ∧ s = k) →
    (johnsonDegree v k s : ℝ) ≤ (scale (Subsets v k) : ℝ) ^ A →
      CountEstimate (johnson v k s) (johnsonDegree v k s) ε ∧ CountEstimate (doubleCover (johnson v k s)) (johnsonDegree v k s) ε

/-- The upper bound, for every regular graph. -/
def UpperBound : Prop := ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), d₀ ≤ d → IsRegular G d →
  Real.log (numDec G d) ≤ Nat.card V * d / 2 * (Real.log d - 2) + ε * (Nat.card V * d)

/-- The lower bound, for the hosts of the criterion. -/
def LowerBound : Prop :=
  ∀ a B A ρ : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ A → 0 < ρ → ∀ nn : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∀ d₁ : ℕ, ∃ N₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), N₀ ≤ Fintype.card V →
      IsHost a B A nn (scale V) G d I J → (∃ ν, PatternLaw a A ρ (scale V) G d I J ν) →
        d₁ ≤ d ∧ 0 < numDec G d ∧ Nat.card V * d / 2 * (Real.log d - 2) - ε * (Nat.card V * d) ≤ Real.log (numDec G d)

theorem hostCounting_of (hU : UpperBound) (hL : LowerBound) : HostCounting := by
  intro a B A ρ ha ha1 hB hA hρ nn ε hε
  obtain ⟨d₀, hU⟩ := hU ε hε
  obtain ⟨N₀, hL⟩ := hL a B A ρ ha ha1 hB hA hρ nn ε hε d₀
  refine ⟨N₀, fun V _ _ G d I J hN hG hν => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hL V G d I J hN hG hν
  have h4 := hU V G d h1 hG.regular
  exact ⟨h2, abs_le.2 ⟨by linarith, by linarith⟩⟩

end Decomp.Count
