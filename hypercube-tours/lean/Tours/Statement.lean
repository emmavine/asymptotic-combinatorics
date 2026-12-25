module

public import Mathlib

/-!
# Random tours in every positive pseudo-dimension: the statements

The edges of a graph on `Fin n` are elements of `Sym2 (Fin n)`; the costs are independent
with common law `ρ`, one for every element of `Sym2 (Fin n)` (those of the diagonal are never
used).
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

/-! ## Sanity checks on the statements -/

/-- A Hamiltonian cycle of the triangle. -/
example : IsTour (univ.filter fun e : Sym2 (Fin 3) => ¬ e.IsDiag) := by
  let p : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    .cons (v := 1) (by simp) (.cons (v := 2) (by simp) (.cons (v := 0) (by simp) .nil))
  refine ⟨0, p, ?_, by decide⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨?_, by decide⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, by simp [p], by decide⟩
  rw [SimpleGraph.Walk.isTrail_def]; decide

example : IsTwoFactor (univ.filter fun e : Sym2 (Fin 3) => ¬ e.IsDiag) := by
  constructor
  · intro e he; exact (mem_filter.1 he).2
  · decide

/-- There is no `2`-factor on two vertices. -/
example : ¬ ∃ M : Finset (Sym2 (Fin 2)), IsTwoFactor M := by unfold IsTwoFactor; decide

end Tours
