module

public import RS.Prob

/-!
# Elementary facts on flipping bits
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

namespace WP1

section Flip

variable {n : ℕ}

lemma flip_apply (j i : Fin n) (v : V n) : flip j v i = if i = j then !v j else v i := by
  unfold flip
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma exists_flip_of_adj {u w : V n} (h : (Q n).Adj u w) : ∃ j, w = flip j u :=
  (Gray3.Q_adj_iff _ _).1 h

lemma wt_flip (j : Fin n) (v : V n) :
    wt (flip j v) + (if v j then 1 else 0) = wt v + (if v j then 0 else 1) := by
  unfold wt
  cases hv : v j
  · have : univ.filter (fun i => flip j v i = true) =
        insert j (univ.filter (fun i => v i = true)) := by
      ext i
      by_cases h : i = j
      · subst h; simp [flip_apply, hv]
      · simp [flip_apply, h]
    rw [this, card_insert_of_notMem (by simp [hv])]
    simp
  · have : univ.filter (fun i => v i = true) =
        insert j (univ.filter (fun i => flip j v i = true)) := by
      ext i
      by_cases h : i = j
      · subst h; simp [flip_apply, hv]
      · simp [flip_apply, h]
    rw [this, card_insert_of_notMem (by simp [flip_apply, hv])]
    simp

lemma even_flip (j : Fin n) (v : V n) : IsEvenV (flip j v) ↔ ¬ IsEvenV v := by
  unfold IsEvenV
  have h := wt_flip j v
  cases hv : v j <;> simp only [hv] at h
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    rw [h, Nat.even_add_one]
  · simp only [↓reduceIte, add_zero] at h
    rw [← h, Nat.even_add_one, not_not]

lemma even_of_adj {u w : V n} (h : (Q n).Adj u w) : IsEvenV w ↔ ¬ IsEvenV u := by
  obtain ⟨j, rfl⟩ := exists_flip_of_adj h
  exact even_flip j u

end Flip

section Deg

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma deg_le_one_of {R : Finset (Sym2 α)} {w : α}
    (h : ∀ e ∈ R, ∀ e' ∈ R, w ∈ e → w ∈ e' → e = e') : deg R w ≤ 1 := by
  unfold deg
  apply card_le_one.2
  intro a ha b hb
  simp only [mem_filter] at ha hb
  exact h a ha.1 b hb.1 ha.2 hb.2

end Deg

namespace Ex16C

variable {m : ℕ}

end Ex16C

end WP1

end RuskeySavage
