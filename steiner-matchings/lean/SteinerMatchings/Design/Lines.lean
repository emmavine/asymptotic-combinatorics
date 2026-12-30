module

public import SteinerMatchings.Laws.Forms
public import NearTransversals.Orderings

@[expose] public section

/-! Symmetry and the exact sum on every one-coordinate line. -/

namespace SteinerMatchings.Design

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Function

variable {d n k h : ℕ} {E : System n}

theorem unique_extension (hE : IsDesign d E) (A : Finset (Fin n)) (hA : A.card + 1 = d) :
    ∃ u, u ∉ A ∧ ∀ t, insert t A ∈ E ↔ t = u := by
  obtain ⟨B, hB⟩ := card_eq_one.mp (hE.2 A hA)
  have he : B ∈ E ∧ A ⊆ B := mem_filter.mp (by rw [hB]; simp)
  have hc : (B \ A).card = 1 := by rw [card_sdiff_of_subset he.2, hE.1 _ he.1]; omega
  obtain ⟨u, hu⟩ := card_eq_one.mp hc
  have hm : u ∈ B ∧ u ∉ A := mem_sdiff.mp (by rw [hu]; simp)
  refine ⟨u, hm.2, ?_⟩
  intro t
  constructor
  · intro ht
    have hh : insert t A ∈ E.filter (fun C => A ⊆ C) :=
      mem_filter.mpr ⟨ht, subset_insert _ _⟩
    rw [hB, mem_singleton] at hh
    have hmem : u ∈ insert t A := hh.symm ▸ hm.1
    exact ((mem_insert.mp hmem).resolve_right hm.2).symm
  · rintro rfl
    rw [← singleton_union, ← hu, union_comm, union_sdiff_of_subset he.2]
    exact he.1

def remaining (i : Fin d) (x : Word d n) : Finset (Fin n) := (univ.erase i).image x

theorem updated_image (i : Fin d) (x : Word d n) (t : Fin n) :
    univ.image (update x i t) = insert t (remaining i x) := by
  have he : (univ.erase i).image (update x i t) = remaining i x := by
    apply image_congr
    intro j hj
    exact update_of_ne (mem_erase.mp hj).1 _ _
  conv_lhs => rw [← insert_erase (mem_univ i), image_insert, update_self, he]

theorem updated_injective (i : Fin d) (x : Word d n) (t : Fin n) :
    Injective (update x i t) ↔ (insert t (remaining i x)).card = d := by
  rw [← updated_image, ← unordered_card]
  rfl

theorem repeated_line {i : Fin d} {x : Word d n} (hr : (remaining i x).card + 1 < d)
    (t : Fin n) : Laws.completion d E (update x i t) = 1 := by
  have hi : ¬ Injective (update x i t) := by
    rw [updated_injective]
    have := card_insert_le t (remaining i x)
    omega
  rw [Laws.completion, if_neg hi]

theorem full_line {i : Fin d} {x : Word d n} (hr : (remaining i x).card + 1 = d)
    {u : Fin n} (hu : u ∉ remaining i x) (he : ∀ t, insert t (remaining i x) ∈ E ↔ t = u)
    (t : Fin n) : Laws.completion d E (update x i t) =
      (if t ∈ remaining i x then 1 else 0) +
      (if t = u then ((n + 1 - d : ℕ) : ℝ) else 0) := by
  by_cases ht : t ∈ remaining i x
  · have hi : ¬ Injective (update x i t) := by
      rw [updated_injective, insert_eq_of_mem ht]
      omega
    have hne : t ≠ u := fun h => hu (h ▸ ht)
    rw [Laws.completion, if_neg hi, if_pos ht, if_neg hne, add_zero]
  · have hi : Injective (update x i t) := by
      rw [updated_injective, card_insert_of_notMem ht, hr]
    rw [Laws.completion, if_pos hi, updated_image, if_neg ht, zero_add]
    simp only [he]

theorem completion_nonneg (d : ℕ) (E : System n) (x : Word d n) :
    0 ≤ Laws.completion d E x := by
  unfold Laws.completion
  split_ifs <;> positivity

theorem completion_balanced (hn : d ≤ n) (hE : IsDesign d E) :
    Laws.Balanced (Laws.completion d E) := by
  refine ⟨completion_nonneg d E, ?_⟩
  intro i x
  have hr : (remaining i x).card + 1 ≤ d := by
    have he := card_erase_add_one (mem_univ i)
    rw [card_univ, Fintype.card_fin] at he
    exact (Nat.add_le_add_right card_image_le 1).trans he.le
  rcases hr.eq_or_lt with hc | hl
  · obtain ⟨u, hu, he⟩ := unique_extension hE _ hc
    have ha : univ.filter (fun t => t ∈ remaining i x) = remaining i x := by ext; simp
    simp only [full_line hc hu he, sum_add_distrib]
    rw [← sum_filter, ha, sum_const, nsmul_eq_mul, mul_one]
    simp only [sum_ite_eq', mem_univ, if_true]
    exact_mod_cast (show (remaining i x).card + (n + 1 - d) = n by omega)
  · simp [repeated_line (E := E) hl]

theorem completion_symmetric (d : ℕ) (E : System n) :
    Laws.Symmetric (Laws.completion d E) := by
  intro σ x
  have he : univ.image (x ∘ σ) = univ.image x := by
    rw [← image_image, image_univ_of_surjective σ.surjective]
  have hi : Injective (x ∘ σ) ↔ Injective x := by
    rw [← unordered_card, ← unordered_card]
    unfold unordered
    rw [he]
  simp only [Laws.completion, hi, he]

end

end SteinerMatchings.Design
