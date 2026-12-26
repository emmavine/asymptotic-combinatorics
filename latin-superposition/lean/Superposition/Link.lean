module

public import Superposition.Steps

/-!
# The ordered intercalates of `par J` are four times the intercalates of `J`
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

theorem quadLink : QuadLink := by
  intro n J hJ
  -- ordered intercalates of `J`: two rows and two columns, ordered
  set P : (Fin n × Fin n) × (Fin n × Fin n) → Prop := fun x =>
    J x.1.1 x.2.1 = J x.1.2 x.2.2 ∧ J x.1.1 x.2.2 = J x.1.2 x.2.1 with hP
  set S := univ.filter fun x : (Fin n × Fin n) × (Fin n × Fin n) => x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧ P x with hS
  have h1 : quad (par J) = S.card := by
    unfold quad
    refine card_bij' (fun t _ => ((t.1.1, t.1.2), (par J t.2.1 t.1.1, par J t.2.2 t.1.1)))
      (fun x _ => ((x.1.1, x.1.2), (J x.1.1 x.2.1, J x.1.1 x.2.2))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨x, x'⟩, c, d⟩ h
      obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 h
      simp only at h1 h2 h3 h4
      refine mem_filter.2 ⟨mem_univ _, h1, latin_ne (par_latin hJ) h2 x, ?_, ?_⟩
      · simp only
        rw [(par_eq_iff hJ c x _).1 rfl, h4, (par_eq_iff hJ c x' _).1 rfl]
      · simp only
        rw [(par_eq_iff hJ d x _).1 rfl, h3, (par_eq_iff hJ d x' _).1 rfl]
    · rintro ⟨⟨x, x'⟩, y, y'⟩ h
      obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 h
      simp only at h1 h2 h3 h4
      refine mem_filter.2 ⟨mem_univ _, h1, fun e => h2 ((J x).injective e), ?_, ?_⟩
      · simp only
        rw [(par_eq_iff hJ _ x y).2 rfl, eq_comm, par_eq_iff hJ, h4]
      · simp only
        rw [(par_eq_iff hJ _ x y').2 rfl, eq_comm, par_eq_iff hJ, h3]
    · rintro ⟨⟨x, x'⟩, c, d⟩ _
      simp only [Prod.mk.injEq, true_and]
      exact ⟨(par_eq_iff hJ c x _).1 rfl, (par_eq_iff hJ d x _).1 rfl⟩
    · rintro ⟨⟨x, x'⟩, y, y'⟩ _
      simp only [Prod.mk.injEq, true_and]
      exact ⟨(par_eq_iff hJ _ x y).2 rfl, (par_eq_iff hJ _ x y').2 rfl⟩
  have Psym : ∀ x, P x ↔ P ((x.1.2, x.1.1), x.2) := fun x => by
    simp only [hP]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨b.symm, a.symm⟩
  have Psym' : ∀ x, P x ↔ P (x.1, (x.2.2, x.2.1)) := fun x => by
    simp only [hP]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨b, a⟩
  -- order the rows
  set S1 := univ.filter fun x : (Fin n × Fin n) × (Fin n × Fin n) => x.1.1 < x.1.2 ∧ x.2.1 ≠ x.2.2 ∧ P x with hS1
  have h2 : S.card = 2 * S1.card := by
    have sp := card_filter_add_card_filter_not (s := S) fun x => x.1.1 < x.1.2
    have a : S.filter (fun x => x.1.1 < x.1.2) = S1 := by
      ext x
      simp only [hS, hS1, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, b, c⟩, d⟩; exact ⟨d, b, c⟩
      · rintro ⟨d, b, c⟩; exact ⟨⟨d.ne, b, c⟩, d⟩
    have b : (S.filter fun x => ¬x.1.1 < x.1.2).card = S1.card := by
      refine card_bij' (fun x _ => ((x.1.2, x.1.1), x.2)) (fun x _ => ((x.1.2, x.1.1), x.2)) ?_ ?_ (fun _ _ => rfl)
        fun _ _ => rfl
      · intro x hx
        obtain ⟨h, d⟩ := mem_filter.1 hx
        obtain ⟨-, e, f, g⟩ := mem_filter.1 h
        exact mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (not_lt.1 d) e.symm, f, (Psym x).1 g⟩
      · intro x hx
        obtain ⟨-, e, f, g⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, e.ne', f, (Psym x).1 g⟩, not_lt.2 e.le⟩
    rw [a, b] at sp; omega
  have h3 : S1.card = 2 * Intercalates.numIntercalates J := by
    unfold Intercalates.numIntercalates
    set S2 := univ.filter fun x : (Fin n × Fin n) × (Fin n × Fin n) =>
      x.1.1 < x.1.2 ∧ x.2.1 < x.2.2 ∧ J x.1.1 x.2.1 = J x.1.2 x.2.2 ∧ J x.1.1 x.2.2 = J x.1.2 x.2.1 with hS2
    have sp := card_filter_add_card_filter_not (s := S1) fun x => x.2.1 < x.2.2
    have a : S1.filter (fun x => x.2.1 < x.2.2) = S2 := by
      ext x
      simp only [hS1, hS2, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, _, c⟩, d⟩; exact ⟨a, d, c⟩
      · rintro ⟨a, d, c⟩; exact ⟨⟨a, d.ne, c⟩, d⟩
    have b : (S1.filter fun x => ¬x.2.1 < x.2.2).card = S2.card := by
      refine card_bij' (fun x _ => (x.1, (x.2.2, x.2.1))) (fun x _ => (x.1, (x.2.2, x.2.1))) ?_ ?_ (fun _ _ => rfl)
        fun _ _ => rfl
      · intro x hx
        obtain ⟨h, d⟩ := mem_filter.1 hx
        obtain ⟨-, e, f, g⟩ := mem_filter.1 h
        exact mem_filter.2 ⟨mem_univ _, e, lt_of_le_of_ne (not_lt.1 d) f.symm, (Psym' x).1 g⟩
      · intro x hx
        obtain ⟨-, e, f, g⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, e, f.ne', (Psym' x).1 g⟩, not_lt.2 f.le⟩
    rw [a, b] at sp; omega
  rw [h1, h2, h3]; ring

end Superposition
