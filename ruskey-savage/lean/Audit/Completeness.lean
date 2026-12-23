module

public import Audit.Standalone

@[expose] public section

/-!
# Two further checks that the Mathlib-only statement loses nothing

* every set of pairwise disjoint edges of `Q_n` is the edge set of a `Subgraph.IsMatching`, so the
  quantification over matching subgraphs covers every matching in the textbook sense;
* a Hamiltonian cycle in Mathlib's sense has length `2^n` and visits every vertex exactly once.
-/

namespace RSAudit

open SimpleGraph

theorem exists_matching_of_disjoint {n : ℕ} (E : Set (Sym2 (Fin n → Bool)))
    (hE : E ⊆ (hypercube n).edgeSet)
    (hd : ∀ e ∈ E, ∀ f ∈ E, ∀ v, v ∈ e → v ∈ f → e = f) :
    ∃ M : (hypercube n).Subgraph, M.IsMatching ∧ M.edgeSet = E := by
  refine ⟨{ verts := {v | ∃ w, s(v, w) ∈ E}
            Adj := fun v w => s(v, w) ∈ E
            adj_sub := fun h => hE h
            edge_vert := fun {v w} h => ⟨w, h⟩
            symm := ⟨fun v w h => by rwa [Sym2.eq_swap]⟩ }, ?_, ?_⟩
  · rintro v ⟨w, hw⟩
    exact ⟨w, hw, fun w' hw' => Sym2.congr_right.1
      (hd _ hw' _ hw v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))⟩
  · ext e
    induction e using Sym2.ind with
    | h x y => rfl

theorem hamiltonianCycle_spec {n : ℕ} {u : Fin n → Bool} {p : (hypercube n).Walk u u}
    (hp : p.IsHamiltonianCycle) : p.length = 2 ^ n ∧ ∀ v, p.support.tail.count v = 1 := by
  refine ⟨?_, (Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.1 hp).2⟩
  rw [hp.length_eq]
  simp

end RSAudit
