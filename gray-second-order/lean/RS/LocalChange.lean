module

public import RS.Prob

/-!
# Neighbourhoods and degrees in subgraphs
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

namespace RuskeySavage.Win

variable {α : Type} [Fintype α] {G T H J : SimpleGraph α}
  {U W C D : Set α} {x y z : α} {k : α → ℕ}

noncomputable def neighbors (T : SimpleGraph α) (v : α) : Finset α := univ.filter (T.Adj v)

noncomputable def val (T : SimpleGraph α) (v : α) := (neighbors T v).card

lemma mem_neighbors : y ∈ neighbors T x ↔ T.Adj x y := by simp [neighbors]

end RuskeySavage.Win
