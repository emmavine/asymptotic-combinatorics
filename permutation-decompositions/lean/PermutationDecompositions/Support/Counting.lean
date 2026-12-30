module

public import PermutationDecompositions.Statement

@[expose] public section

/-! Encoding a permutation of bounded support by a fixed number of ordered pairs. -/

namespace PermutationDecompositions.Support

open Finset Equiv Equiv.Perm
open scoped Classical

variable {s n : ℕ} {X : Finset (Fin n)}

/-- Diagonal pairs encode empty slots, since every recorded letter moves. -/
private def Encodes (t : Perm (Fin n)) (c : Fin s → X × X) : Prop :=
  (∀ i ∈ t.support, ∃ j, (c j).1.val = i ∧ (c j).2.val = t i) ∧
  ∀ j, (c j).1.val ≠ (c j).2.val → t (c j).1.val = (c j).2.val

private theorem exists_code (a : X) (t : Perm (Fin n)) (ht : t.support ⊆ X)
    (hs : t.support.card ≤ s) : ∃ c : Fin s → X × X, Encodes t c := by
  obtain ⟨e⟩ : Nonempty (↥t.support ↪ Fin s) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe] using hs)
  let p : ↥t.support → X × X := fun i =>
    (⟨i.val, ht i.property⟩, ⟨t i.val, ht (apply_mem_support.mpr i.property)⟩)
  let c : Fin s → X × X := fun j =>
    if h : ∃ i, e i = j then p h.choose else (a, a)
  refine ⟨c, ?_, ?_⟩
  · intro i hi
    let x : ↥t.support := ⟨i, hi⟩
    have hex : ∃ y, e y = e x := ⟨x, rfl⟩
    have h : c (e x) = p x := by
      unfold c
      rw [dif_pos hex, e.injective hex.choose_spec]
    exact ⟨e x, by rw [h], by rw [h]⟩
  · intro j
    unfold c
    split
    · exact fun _ => rfl
    · exact fun h => (h rfl).elim

private theorem agrees {t u : Perm (Fin n)} {c : Fin s → X × X}
    (ht : Encodes t c) (hu : Encodes u c) (i : Fin n) (hi : i ∈ t.support) :
    u i = t i := by
  obtain ⟨j, hx, hy⟩ := ht.1 i hi
  have he := hu.2 j (by rw [hx, hy]; exact (mem_support.mp hi).symm)
  rwa [hx, hy] at he

private theorem unique {t u : Perm (Fin n)} {c : Fin s → X × X}
    (ht : Encodes t c) (hu : Encodes u c) : t = u := by
  apply support_congr _ (agrees hu ht)
  intro i hi
  rw [mem_support, agrees ht hu i hi]
  exact mem_support.mp hi

theorem bound_sharp {s n : ℕ} (X : Finset (Fin n)) (hx : X.Nonempty)
    (T : Finset (Perm (Fin n))) (h : ∀ t ∈ T, t.support ⊆ X ∧ t.support.card ≤ s) :
    T.card ≤ X.card ^ (2*s) := by
  obtain ⟨a, ha⟩ := hx
  choose c hc using fun t : T =>
    exists_code ⟨a, ha⟩ t.val (h _ t.property).1 (h _ t.property).2
  have hinj : Function.Injective c := by
    intro t u he
    exact Subtype.ext (unique (hc t) (he.symm ▸ hc u : Encodes u.val (c t)))
  have hb := Fintype.card_le_of_injective c hinj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    pow_mul, sq] using hb

theorem bound {s n : ℕ} (X : Finset (Fin n)) (hx : X.Nonempty)
    (T : Finset (Perm (Fin n))) (h : ∀ t ∈ T, t.support ⊆ X ∧ t.support.card ≤ s) :
    T.card ≤ (X.card + 1) ^ (2*s) :=
  (bound_sharp X hx T h).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)

end PermutationDecompositions.Support
