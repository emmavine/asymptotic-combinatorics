module

public import IndepGray

/-!
# Checks of the definitions

The definitions on very small graphs, the degenerate cases (no vertex, one vertex), and the main theorem written
out with Mathlib notions only.
-/

@[expose] public section

open Polynomial SimpleGraph Finset

namespace IndepGray

/-! ## Very small graphs -/

section Tests

/-- Three isolated vertices: the eight sets of a cube, and signed count `0`. -/
example : Fintype.card (IndepSet (⊥ : SimpleGraph (Fin 3))) = 8 := by decide
example : (indepPoly (⊥ : SimpleGraph (Fin 3))).eval (-1) = 0 := by
  rw [eval_indepPoly]; decide

/-- A triangle: the empty set and three singletons, signed count `-2`. -/
example : Fintype.card (IndepSet (⊤ : SimpleGraph (Fin 3))) = 4 := by decide
example : (indepPoly (⊤ : SimpleGraph (Fin 3))).eval (-1) = -2 := by
  rw [eval_indepPoly]; decide

/-- The independence polynomial of an edge is `1 + 2X`. -/
example : indepPoly (⊤ : SimpleGraph (Fin 2)) = 1 + 2 * X := by
  have h : (Finset.univ : Finset (IndepSet (⊤ : SimpleGraph (Fin 2)))) =
      {⟨∅, by simp⟩, ⟨{0}, by simp⟩, ⟨{1}, by simp⟩} := by decide
  rw [indepPoly, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp; ring

/-- Two isolated vertices: the four sets form a Hamiltonian cycle, and the criterion holds. -/
example : CycleCriterion (⊥ : SimpleGraph (Fin 2)) := by
  refine ⟨fun _ => by rw [eval_indepPoly]; decide, fun _ => ?_⟩
  let G := indepGraph (⊥ : SimpleGraph (Fin 2))
  let s : Finset (Fin 2) → IndepSet (⊥ : SimpleGraph (Fin 2)) := fun S => ⟨S, fun _ _ _ _ _ h => h⟩
  have h1 : G.Adj (s ∅) (s {0}) := by change Finset.card _ = 1; decide
  have h2 : G.Adj (s {0}) (s {0, 1}) := by change Finset.card _ = 1; decide
  have h3 : G.Adj (s {0, 1}) (s {1}) := by change Finset.card _ = 1; decide
  have h4 : G.Adj (s {1}) (s ∅) := by change Finset.card _ = 1; decide
  refine ⟨s ∅, .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨?_, fun a => by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail]
    revert a; decide⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  refine ⟨?_, by simp, ?_⟩
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]; decide
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail]; decide

/-- An edge: the three sets form a path but no cycle; the signed count is `-1`. -/
example : PathCriterion (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨fun _ => by rw [eval_indepPoly]; decide, fun _ => ?_⟩
  let G := indepGraph (⊤ : SimpleGraph (Fin 2))
  let s0 : IndepSet (⊤ : SimpleGraph (Fin 2)) := ⟨{0}, by simp⟩
  let s1 : IndepSet (⊤ : SimpleGraph (Fin 2)) := ⟨{1}, by simp⟩
  let e : IndepSet (⊤ : SimpleGraph (Fin 2)) := ⟨∅, by simp⟩
  have h1 : G.Adj s0 e := by change Finset.card _ = 1; decide
  have h2 : G.Adj e s1 := by change Finset.card _ = 1; decide
  exact ⟨s0, s1, .cons h1 (.cons h2 .nil), fun a => by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
    revert a; decide⟩

end Tests

/-! ## Degenerate graphs -/

instance : Unique (IndepSet (⊥ : SimpleGraph (Fin 0))) where
  default := ⟨∅, by simp⟩
  uniq S := Subtype.ext (Subsingleton.elim _ _)

/-- No vertex: one independent set, a path and no cycle; both criteria hold. -/
example : ¬ HasHamiltonianCycle (indepGraph (⊥ : SimpleGraph (Fin 0))) ∧
    HasHamiltonianPath (indepGraph (⊥ : SimpleGraph (Fin 0))) ∧
    (indepPoly (⊥ : SimpleGraph (Fin 0))).eval (-1) = 1 := by
  have h1 : (indepPoly (⊥ : SimpleGraph (Fin 0))).eval (-1) = 1 := by
    rw [eval_indepPoly]; simp [show (default : IndepSet (⊥ : SimpleGraph (Fin 0))).1 = ∅ from rfl]
  refine ⟨fun h => by have := cycle_necessary h; omega, ?_, h1⟩
  refine ⟨default, default, .nil, fun a => ?_⟩
  rw [Unique.eq_default a]; simp

/-- One vertex: `I(H)` is an edge, `I(H;-1) = 0` and there is no cycle: the cycle criterion fails. -/
example : ¬ CycleCriterion (⊥ : SimpleGraph (Fin 1)) := by
  intro h
  have h0 : (indepPoly (⊥ : SimpleGraph (Fin 1))).eval (-1) = 0 := by
    rw [eval_indepPoly]; decide
  obtain ⟨a, p, hp⟩ := h.2 h0
  have h3 := hp.isCycle.three_le_length
  have h2 : Fintype.card (IndepSet (⊥ : SimpleGraph (Fin 1))) = 2 := by decide
  have := hp.length_eq
  omega

/-! ## The statement unfolded -/

open Classical in
/-- The main theorem written out with Mathlib notions only, without the definitions of `Statement.lean`. -/
example : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
    Fintype.card V = 59 * m + 5 ∧ H.Connected ∧ (∀ v, H.degree v ≤ 38) ∧
    (∑ S : {S : Finset V // ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y}, (-1 : ℤ) ^ S.1.card) = 0 ∧
    ∀ G : SimpleGraph {S : Finset V // ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y},
      (∀ S T, G.Adj S T ↔ (symmDiff S.1 T.1).card = 1) →
      ¬ ∃ a b, ∃ p : G.Walk a b, p.support.Nodup ∧ ∀ x, x ∈ p.support := by
  obtain ⟨m₀, h⟩ := mainStatement
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨V, hV, H, hc, hcon, hd, h0, -, hP⟩ := h m hm
  refine ⟨V, hV, H, hc, hcon, fun v => (H.degree_le_maxDegree v).trans hd, ?_, ?_⟩
  · have e : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) ↔ H.IsIndepSet (S : Set V) := by
      intro S
      exact ⟨fun h x hx y hy _ => h x hx y hy, fun h x hx y hy a => h hx hy (H.ne_of_adj a) a⟩
    rw [eval_indepPoly] at h0
    rw [← h0]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight e) _ _ fun _ => rfl
  · rintro G hG ⟨a, b, p, hn, hall⟩
    have e : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) ↔ H.IsIndepSet (S : Set V) := by
      intro S
      exact ⟨fun h x hx y hy _ => h x hx y hy, fun h x hx y hy a => h hx hy (H.ne_of_adj a) a⟩
    let f : G →g indepGraph H := ⟨Equiv.subtypeEquivRight e, fun {S T} h => (hG S T).1 h⟩
    apply hP
    refine ⟨f a, f b, p.map f, ?_⟩
    have hf : Function.Bijective f := (Equiv.subtypeEquivRight e).bijective
    exact (show p.IsHamiltonian from
      (SimpleGraph.Walk.IsPath.mk' hn).isHamiltonian_of_mem hall).map hf

end IndepGray
