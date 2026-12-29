module

public import ArcMarginals.Toolbox.Walk

@[expose] public section

/-!
# Dispersion for products of different transition matrices

Between two consecutive sets of reachable states the bipartite graph of the nonzero entries has small degeneracy, by
the edge isoperimetric inequality. Hence each factor has a small quadratic norm.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Proofs

open Finset SimpleGraph ArcMarginals Filter Topology

variable {n : ℕ} {α : Type*} [Fintype α]

/-! ## Edges between few places -/

/-- Ordered adjacent pairs inside a set of positions: at most `|S| log₂ |S|`. -/
lemma card_adj_inside_le (S : Finset (V n)) :
    ((univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∈ S ∧ (Q n).Adj q.1 q.2).card : ℝ) ≤
      S.card * Real.logb 2 S.card := by
  classical
  have h1 := edgeIso_proved n S
  have h2 : (univ.filter fun q : V n × V n => q.1 ∈ S ∧ (Q n).Adj q.1 q.2).card ≤ S.card * n := by
    have h3 : (univ.filter fun q : V n × V n => q.1 ∈ S ∧ (Q n).Adj q.1 q.2) ⊆
        (S ×ˢ (univ : Finset (Fin n))).image fun q => (q.1, fl q.2 q.1) := by
      rintro ⟨u, v⟩ hq
      obtain ⟨hu, huv⟩ := (mem_filter.1 hq).2
      obtain ⟨i, hi⟩ := adj_iff_flip.1 huv
      exact mem_image.2 ⟨(u, i), mem_product.2 ⟨hu, mem_univ _⟩, Prod.ext rfl hi.symm⟩
    refine (card_le_card h3).trans (card_image_le.trans_eq ?_)
    rw [card_product, card_univ, Fintype.card_fin]
  have h4 : (univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∈ S ∧ (Q n).Adj q.1 q.2).card +
      (univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∉ S ∧ (Q n).Adj q.1 q.2).card =
      (univ.filter fun q : V n × V n => q.1 ∈ S ∧ (Q n).Adj q.1 q.2).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext q; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]
      intro q hq hq'
      exact (mem_filter.1 hq').2.2.1 (mem_filter.1 hq).2.2.1
  have h5 : ((univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∈ S ∧ (Q n).Adj q.1 q.2).card : ℝ) +
      ((univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∉ S ∧ (Q n).Adj q.1 q.2).card : ℝ) ≤
      S.card * n := by exact_mod_cast h4.le.trans h2
  have h6 : (S.card : ℝ) * (n - Real.logb 2 S.card) =
      S.card * n - S.card * Real.logb 2 S.card := by ring
  rw [h6] at h1
  have h7 : ((univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∉ S ∧ (Q n).Adj q.1 q.2).card : ℝ) ≥
      S.card * n - S.card * Real.logb 2 S.card := by convert h1
  linarith

/-! ## One step -/

/-- Hypotheses on one transition matrix. -/
structure StepHyp (n : ℕ) (c₀ η : ℝ) (P : α → α → ℝ) (pd pa : α → V n) : Prop where
  nonneg : ∀ u v, 0 ≤ P u v
  small : ∀ u v, P u v ≤ η
  row : ∀ u, ∑ v, P u v ≤ 1
  col : ∀ v, ∑ u, P u v ≤ 1
  adj : ∀ u v, P u v ≠ 0 → (Q n).Adj (pd u) (pa v)
  fib_d : ∀ x, ((univ.filter fun u => pd u = x).card : ℝ) ≤ c₀
  fib_a : ∀ x, ((univ.filter fun u => pa u = x).card : ℝ) ≤ c₀

end Toolbox.Proofs

namespace Toolbox

open Finset SimpleGraph ArcMarginals Filter Topology Proofs

end Toolbox
