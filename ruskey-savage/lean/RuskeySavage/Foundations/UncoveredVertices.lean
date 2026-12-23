module

public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.EdgeSets

@[expose] public section

/-!
# Uncovered vertices of a maximal matching
-/

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

namespace UncoveredVertices

section Signs

variable {n : ℕ}

lemma deg_ne_zero_of_mem {M : Finset (Sym2 (V n))} {v w : V n} (h : s(v, w) ∈ M) :
    deg M v ≠ 0 :=
  Nat.pos_iff_ne_zero.1 (deg_pos_iff.2 ⟨_, h, Sym2.mem_mk_left _ _⟩)

lemma not_adj_uncovered {M : Finset (Sym2 (V n))} (hM : IsMaximalMatchingOf (Q n) M)
    {u w : V n} (hadj : (Q n).Adj u w) (hu : deg M u = 0) (hw : deg M w = 0) : False := by
  have he : s(u, w) ∈ (Q n).edgeSet := hadj
  have heM : s(u, w) ∉ M := fun h => deg_ne_zero_of_mem h hu
  apply hM.2 _ he heM
  refine ⟨fun e he' => ?_, fun v => ?_⟩
  · rcases mem_insert.1 he' with rfl | he'
    · exact he
    · exact hM.1.1 e he'
  · rw [deg_insert heM]
    split_ifs with hv
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · rw [hu]
      · rw [hw]
    · simpa using hM.1.2 v

end Signs

end UncoveredVertices

end RuskeySavage
