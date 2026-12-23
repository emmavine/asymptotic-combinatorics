module

public import Mathlib

/-!
# Random tours in every positive pseudo-dimension

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

The edges of the complete graph on `n` vertices get independent costs with common law `ρ` on `[0,∞)`, whose
distribution function satisfies `F(t) / t^s → 1` as `t ↓ 0`, where `s > 0`. Two statements are proved, without any
hypothesis:

* `tourLimit`: if the costs have a finite `p`th moment, `1 ≤ p < ∞`, then `n^(1/s-1) T_n → β_{2,s}` in `L^p`, where
  `T_n` is the least cost of a tour and `β_{2,s} > 0`; the same holds for the least cost of a `2`-factor;
* `equationSolved`: for every integer `r ≥ 1` and every `s > 0` the equation `P(X ≥ x) = h_r(E (x+X)_+^s)` has exactly
  one solution in law, and `P(|X| ≥ t) ≤ C exp(-c t^s)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Tours

/-! ## The equation and the constant -/

/-- `h_r(a) = e^{-a} ∑_{j<r} a^j / j!`, the probability that a Poisson variable of mean `a`
is less than `r`. -/
noncomputable def hr (r : ℕ) (a : ℝ) : ℝ :=
  Real.exp (-a) * ∑ j ∈ range r, a ^ j / (j.factorial : ℝ)

/-- `(x)_+^s`. -/
noncomputable def ppow (s x : ℝ) : ℝ := (max x 0) ^ s

/-- `A(x) = E (x + X)_+^s` for `X` of law `μ`. -/
noncomputable def Afun (s : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ y, ppow s (x + y) ∂μ

/-- `μ` solves the equation `P(X ≥ x) = h_r(A(x))`, `A(x) = E (x+X)_+^s < ∞`. -/
structure IsSolution (r : ℕ) (s : ℝ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  integrable : ∀ x, Integrable (fun y => ppow s (x + y)) μ
  eq : ∀ x, μ.real (Set.Ici x) = hr r (Afun s μ x)

/-- `β_{r,s} = s / (2(s+1)) E (X₁ + X₂)_+^{s+1}` for `X₁, X₂` independent of law `μ`. -/
noncomputable def beta (s : ℝ) (μ : Measure ℝ) : ℝ :=
  s / (2 * (s + 1)) * ∫ x, ∫ y, ppow (s + 1) (x + y) ∂μ ∂μ

/-! ## The costs -/

/-- The law `ρ` is carried by `[0, ∞)` and `F(t) / t^s → 1` as `t ↓ 0`. -/
structure IsCostLaw (s : ℝ) (ρ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ρ
  nonneg : ρ (Set.Iio 0) = 0
  zero : Tendsto (fun t : ℝ => ρ.real (Set.Iic t) / t ^ s) (𝓝[>] 0) (𝓝 1)

/-- Independent costs of law `ρ` on all pairs of vertices. -/
noncomputable def costs (n : ℕ) (ρ : Measure ℝ) : Measure (Sym2 (Fin n) → ℝ) :=
  Measure.pi fun _ => ρ

/-! ## Tours and factors of the complete graph -/

/-- The edge set of a cycle through all the vertices. -/
def IsTour {n : ℕ} (M : Finset (Sym2 (Fin n))) : Prop :=
  ∃ (v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk v v),
    p.IsHamiltonianCycle ∧ M = p.edges.toFinset

/-- A set of edges of the complete graph in which every vertex has degree two, that is, a set
of disjoint cycles covering all the vertices. -/
def IsTwoFactor {n : ℕ} (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ v, #{e ∈ M | v ∈ e} = 2

open Classical in
/-- The least cost of a set of edges satisfying `P` (`0` if there is none). -/
noncomputable def leastCost {n : ℕ} (P : Finset (Sym2 (Fin n)) → Prop)
    (z : Sym2 (Fin n) → ℝ) : ℝ :=
  if h : ({M | P M} : Finset (Finset (Sym2 (Fin n)))).Nonempty then
    ({M | P M} : Finset (Finset (Sym2 (Fin n)))).inf' h fun M => ∑ e ∈ M, z e
  else 0

/-- `T_n`, the least cost of a tour. -/
noncomputable def tourCost {n : ℕ} (z : Sym2 (Fin n) → ℝ) : ℝ := leastCost IsTour z

/-- The least cost of a `2`-factor. -/
noncomputable def factorCost {n : ℕ} (z : Sym2 (Fin n) → ℝ) : ℝ := leastCost IsTwoFactor z

/-- **Theorem 1.** `n^{1/s-1} T_n → β_{2,s}` in `L^p`, and the same for `2`-factors. -/
def TourLimit : Prop :=
  ∀ (s : ℝ) (p : ℝ≥0∞) (ρ μ : Measure ℝ), 0 < s → 1 ≤ p → p ≠ ⊤ → IsCostLaw s ρ →
    MemLp id p ρ → IsSolution 2 s μ → 0 < beta s μ ∧
      Tendsto (fun n : ℕ => eLpNorm (fun z => (n : ℝ) ^ (1 / s - 1) * tourCost z - beta s μ) p
        (costs n ρ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun z => (n : ℝ) ^ (1 / s - 1) * factorCost z - beta s μ) p
        (costs n ρ)) atTop (𝓝 0)

/-! ## Theorem 2 -/

/-- Existence and uniqueness of the solution, with its tails. -/
def EquationSolved : Prop :=
  ∀ (r : ℕ) (s : ℝ), 1 ≤ r → 0 < s →
    (∃! μ : Measure ℝ, IsSolution r s μ) ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ μ, IsSolution r s μ → ∀ t : ℝ, 0 ≤ t →
      μ.real {x | t ≤ |x|} ≤ C * Real.exp (-c * t ^ s)

/-! ## The theorems -/

/-- **Theorem 1.** The limit of the least cost of a tour and of a `2`-factor. -/
theorem tourLimit : TourLimit := by sorry

/-- **Theorem 2, first part.** The equation has a unique solution, with its tails. -/
theorem equationSolved : EquationSolved := by sorry

end Tours
