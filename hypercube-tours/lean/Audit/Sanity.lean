module

public import HyperTours.Basic

/-!
# Checks of the definitions
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace HyperTours

open Tours

/-- A tour of the hypercube uses `2^n` edges. -/
lemma card_of_isTour {n : ℕ} {M : Finset (Sym2 (Cube n))} (h : IsTour (Q n) M) : #M = 2 ^ n := by
  obtain ⟨v, p, hp, rfl⟩ := h
  rw [List.toFinset_card_of_nodup hp.isCycle.isTrail.edges_nodup, p.length_edges,
    hp.length_eq]
  simp

/-- With all costs equal to one, the least cost of a tour is `2^n` (`n ≥ 2`). In particular the
tours are not an empty family, for which the least cost would be `0` by convention. -/
lemma tourCost_one {n : ℕ} (hn : 2 ≤ n) : tourCost n (fun _ => 1) = 2 ^ n := by
  classical
  obtain ⟨M, hM⟩ := exists_tour_cube hn
  have hne : ({M | IsTour (Q n) M} : Finset (Finset (Sym2 (Cube n)))).Nonempty :=
    ⟨M, mem_filter.2 ⟨mem_univ _, hM⟩⟩
  have h : ∀ M ∈ ({M | IsTour (Q n) M} : Finset (Finset (Sym2 (Cube n)))),
      ∑ _e ∈ M, (1:ℝ) = 2 ^ n := by
    intro M hM
    rw [sum_const, card_of_isTour (mem_filter.1 hM).2]
    simp
  unfold tourCost leastCost
  rw [dif_pos hne, inf'_congr hne rfl h, inf'_const]

/-- The hypotheses of the convergence theorem can be met, for every `p`. -/
lemma hypotheses_satisfiable (p : ℝ≥0∞) :
    ∃ ρ μ : Measure ℝ, IsCostLaw 1 ρ ∧ MemLp id p ρ ∧ IsSolution 2 1 μ := by
  obtain ⟨μ, hμ, -⟩ := (equationSolved 2 1 one_le_two one_pos).1
  have := isCostLaw_uniform.prob
  refine ⟨_, μ, isCostLaw_uniform, ?_, hμ⟩
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [id_eq, Real.norm_of_nonneg hx.1]
  exact hx.2

end HyperTours
