module

public import Gray.DegreeCounts

/-!
# Matchings on a set of vertices and their extensions
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (deg verts uncovered deg_union_of_disjoint deg_le_of_subset deg_pos_iff)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A M N : Finset (Sym2 α)} {S : Finset α}

def target (S : Finset α) (v : α) : ℕ := if v ∈ S then 1 else 0
def covering (G : SimpleGraph α) (S : Finset α) := factors G (target S)

lemma mem_covering : M ∈ covering G S ↔
    (∀ e ∈ M, e ∈ G.edgeSet) ∧ (∀ v, deg M v = target S v) := by
  rw [covering,factors,mem_filter,mem_edgeFamily]

end Gray3.DegreeModel
