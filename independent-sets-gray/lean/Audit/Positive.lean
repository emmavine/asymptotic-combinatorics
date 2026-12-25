module

public import IndepPos.Bipartite
public import IndepPos.Five.Main

/-!
# Tests: the statements are not vacuous

* `cycle_of_edgeless`, `path_of_matching` : consequences of `bipartiteStatement` for two infinite families; in the second
  one there is a Hamiltonian path but no Hamiltonian cycle.
* `indep_lineGraph_iff` : independent sets of the line graph are the matchings.
-/

@[expose] public section

namespace IndepPos

open Finset IndepGray

/-- Large hypercubes: `n` isolated vertices. -/
theorem cycle_of_edgeless : ∃ n₀ : ℕ, ∀ n ≥ n₀, HasHamiltonianCycle (indepGraph (⊥ : SimpleGraph (Fin n))) := by
  obtain ⟨n₀, h⟩ := bipartiteStatement 0
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have h1 := (h (Fin n) ⊥ (by rw [Fintype.card_fin]; exact (le_max_left _ _).trans hn)
    ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun h => absurd h (by simp)⟩ (by simp)).1
  refine h1.2 ?_
  have h2 : (((indepPoly (⊥ : SimpleGraph (Fin n))).eval (-1) : ℤ) : ℝ) = 0 := by
    rw [eval_eq_sum_chi (A := sub ⊥ univ) fun S => by rw [mem_sub]; exact ⟨fun h => h.2, fun h => ⟨subset_univ _, h⟩⟩]
    exact sgs_single (mem_univ ⟨0, by have := (le_max_right n₀ 1).trans hn; omega⟩) fun r _ => by simp
  exact_mod_cast h2

/-- `k` disjoint edges. -/
def edges (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (k : ℕ) : DecidableRel (edges k).Adj := fun x y => inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))

lemma edges_one (k : ℕ) (r : Fin k × Bool) : (univ.filter fun x => (edges k).Adj r x).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨a1, a2⟩ := (mem_filter.1 ha).2
  obtain ⟨b1, b2⟩ := (mem_filter.1 hb).2
  refine Prod.ext (a1.symm.trans b1) ?_
  revert a2 b2; cases r.2 <;> cases a.2 <;> cases b.2 <;> simp

/-- Large disjoint unions of edges: a Hamiltonian path, but no Hamiltonian cycle. -/
theorem path_of_matching : ∃ k₀ : ℕ, ∀ k ≥ k₀, HasHamiltonianPath (indepGraph (edges k)) ∧
    ¬ HasHamiltonianCycle (indepGraph (edges k)) := by
  obtain ⟨n₀, h⟩ := bipartiteStatement 1
  refine ⟨n₀, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := h (Fin k × Bool) (edges k) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)
    ⟨SimpleGraph.Coloring.mk (fun x => if x.2 then 0 else 1) fun {x y} h => by
      have := h.2; revert this; cases x.2 <;> cases y.2 <;> simp⟩
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]; exact edges_one k v)
  have h3 : (((indepPoly (edges k)).eval (-1) : ℤ) : ℝ) = sgs (edges k) univ :=
    eval_eq_sum_chi fun S => by rw [mem_sub]; exact ⟨fun h => h.2, fun h => ⟨subset_univ _, h⟩⟩
  obtain ⟨m, -, h4⟩ := sgs_double (H := edges k) _ univ le_rfl (fun r _ => edges_one k r) fun r _ =>
    ⟨(r.1, !r.2), mem_univ _, rfl, by cases r.2 <;> simp⟩
  rw [h4] at h3
  have h5 : (indepPoly (edges k)).eval (-1) = (-1) ^ m := by exact_mod_cast h3
  refine ⟨h2.2 (by rw [h5]; simp [abs_pow]), fun hc => ?_⟩
  have h6 := h1.1 hc
  rw [h5] at h6
  exact pow_ne_zero m (by norm_num) h6

/-- Independent sets of the line graph are the sets of pairwise disjoint edges. -/
theorem indep_lineGraph_iff {V : Type} (G : SimpleGraph V) (S : Set G.edgeSet) :
    G.lineGraph.IsIndepSet S ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ v, ¬ (v ∈ a.1 ∧ v ∈ b.1) := by
  constructor
  · intro h a ha b hb hab v hv
    exact h ha hb hab (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hab, v, hv⟩)
  · intro h a ha b hb hab hadj
    obtain ⟨-, v, hv⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hadj
    exact h a ha b hb hab v hv

end IndepPos
