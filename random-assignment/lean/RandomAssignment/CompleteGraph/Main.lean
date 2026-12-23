module

public import RandomAssignment.CompleteGraph.Limit

/-!
# `E C(K_{n,n}) = ∑_{k ≤ n} 1/k²` and `RandomAssignment.CompleteGraphLimit`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace RandomAssignment

open CompleteGraph

/-- `minCost` of the complete graph is the least cost of a matching of size `n`. -/
lemma minCost_univ_eq_cmin (n : ℕ) (u : Fin n → Fin n → ℝ) :
    minCost univ (fun e : Fin n × Fin n => u e.1 e.2) = cmin u n univ := by
  have hP : (perfectMatchings (univ : Finset (Fin n × Fin n))).Nonempty :=
    ⟨1, by simp [perfectMatchings]⟩
  have hn : (univ : Finset (Fin n)).card ≤ (univ : Finset (Fin n)).card := le_rfl
  have hc : cmin u n univ = c u univ univ := by
    obtain ⟨S, hS, hSc⟩ := exists_cmin u (r := n) (by simp) (univ : Finset (Fin n))
    rw [← hSc, eq_univ_of_card S (by simpa using hS)]
  rw [hc, minCost_eq hP]
  refine le_antisymm (le_c hn fun M hM => ?_) (le_inf' _ _ fun σ _ => ?_)
  · obtain ⟨hMm, hMr, _⟩ := mem_mset.1 hM
    have h : ∀ a, ∃ b, M a = some b := fun a => mem_rows.1 (hMr ▸ mem_univ a)
    choose g hg using h
    have hinj : Function.Injective g := fun a a' h => hMm a a' (g a) (hg a) (h ▸ hg a')
    refine (inf'_le _ (show Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj)
      ∈ perfectMatchings univ by simp [perfectMatchings])).trans_eq ?_
    exact sum_congr rfl fun a _ => by simp [hg a]
  · have hM : (fun a => some (σ a)) ∈ mset (univ : Finset (Fin n)) univ := by
      refine mem_mset.2 ⟨fun a a' b h1 h2 => ?_, by simp [rows], fun _ _ _ => mem_univ _⟩
      exact σ.injective ((Option.some_inj.1 h1).trans (Option.some_inj.1 h2).symm)
    exact c_le hM

/-- **Parisi's formula** for the complete bipartite graph with mean one exponential costs. -/
theorem expected_minCost_completeGraph (n : ℕ) :
    ∫ w, minCost (univ : Finset (Fin n × Fin n)) w ∂costLaw n
      = ∑ k ∈ range n, 1 / ((k : ℝ) + 1) ^ 2 := by
  have h : unit n n = Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => expMeasure 1 := rfl
  have hmp := measurePreserving_curry_cost n
  rw [← V_square n]
  change _ = ∫ w, cmin w n univ ∂unit n n
  rw [h, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (measurable_minCost _).aestronglyMeasurable]
  simp_rw [minCost_univ_eq_cmin]

/-- The limit `π² / 6`: the statement `CompleteGraphLimit`, without any hypothesis. -/
theorem completeGraphLimit : CompleteGraphLimit := by
  unfold CompleteGraphLimit
  simp_rw [expected_minCost_completeGraph]
  have h : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h0
  exact h.tendsto_sum_nat

end RandomAssignment
