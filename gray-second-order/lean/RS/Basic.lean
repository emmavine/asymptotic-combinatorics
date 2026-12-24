module

public import RS.Prob

/-!
# Elementary facts on degrees and on the edges of the cube
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma deg_le_of_subset {F G : Finset (Sym2 α)} (h : F ⊆ G) (v : α) : deg F v ≤ deg G v :=
  card_le_card (filter_subset_filter _ h)

lemma deg_union_of_disjoint {F G : Finset (Sym2 α)} (h : Disjoint F G) (v : α) :
    deg (F ∪ G) v = deg F v + deg G v := by
  unfold deg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

lemma deg_pos_iff {F : Finset (Sym2 α)} {v : α} : 0 < deg F v ↔ ∃ e ∈ F, v ∈ e := by
  unfold deg
  rw [card_pos]
  constructor
  · rintro ⟨e, he⟩
    rw [mem_filter] at he
    exact ⟨e, he.1, he.2⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, mem_filter.2 ⟨he, hv⟩⟩

lemma deg_eq_zero_iff {F : Finset (Sym2 α)} {v : α} : deg F v = 0 ↔ ∀ e ∈ F, v ∉ e := by
  unfold deg
  rw [card_eq_zero, filter_eq_empty_iff]

lemma eq_of_deg_le_one {F : Finset (Sym2 α)} {v : α} (h : deg F v ≤ 1) {e e' : Sym2 α}
    (he : e ∈ F) (he' : e' ∈ F) (hv : v ∈ e) (hv' : v ∈ e') : e = e' :=
  card_le_one.1 h e (mem_filter.2 ⟨he, hv⟩) e' (mem_filter.2 ⟨he', hv'⟩)

lemma deg_insert {F : Finset (Sym2 α)} {e : Sym2 α} (he : e ∉ F) (u : α) :
    deg (insert e F) u = deg F u + if u ∈ e then 1 else 0 := by
  unfold deg
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => he (mem_filter.1 h').1)]
  · simp

end Generic

end RuskeySavage

namespace RuskeySavage

open Finset SimpleGraph

section CubeLemmas

variable {n : ℕ}

@[simp] lemma flip_flip (j : Fin n) (v : V n) : flip j (flip j v) = v := by
  unfold flip
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma flip_apply_self (j : Fin n) (v : V n) : flip j v j = !v j := by
  simp [flip]

lemma flip_apply_ne {j i : Fin n} (h : i ≠ j) (v : V n) : flip j v i = v i := by
  simp [flip, Function.update_of_ne h]

lemma adj_flip (j : Fin n) (v : V n) : (Q n).Adj v (flip j v) :=
  (Gray3.Q_adj_iff v (flip j v)).2 ⟨j, rfl⟩

lemma adj_iff_flip {v w : V n} : (Q n).Adj v w ↔ ∃ j, w = flip j v :=
  Gray3.Q_adj_iff v w

lemma flip_ne (j : Fin n) (v : V n) : flip j v ≠ v := fun h =>
  (Q n).irrefl (h ▸ adj_flip j v)

lemma flip_inj_left {j j' : Fin n} {v : V n} (h : flip j v = flip j' v) : j = j' := by
  by_contra hne
  have := congrFun h j
  rw [flip_apply_self, flip_apply_ne hne] at this
  cases hv : v j <;> simp_all

end CubeLemmas

end RuskeySavage
