module

public import SteinerMatchings.Reading.Reduction

@[expose] public section

/-! Adjoining a copy of every deleted letter to one monomial. -/

namespace SteinerMatchings.Reading

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Sectors
open scoped Real

variable {n M : ℕ} {β : ℝ} {D T : Finset (Fin n)} {v : Vec (Fin n)} {ι : Type}

open Design MeasureTheory

variable [Fintype ι]

def extended (D : Finset (Fin n)) (f : ι → Fin n) : ι ⊕ D → Fin n :=
  Sum.elim f Subtype.val

theorem extended_image (D : Finset (Fin n)) (f : ι → Fin n) :
    univ.image (extended D f) = univ.image f ∪ D := by
  ext x
  simp only [mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i | j, h⟩
    · exact Or.inl ⟨i, h⟩
    · change j.val = x at h
      exact Or.inr (h ▸ j.property)
  · rintro (⟨i, hi⟩ | hx)
    · exact ⟨Sum.inl i, hi⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩

theorem extended_univ (D : Finset (Fin n)) (f : ι → Fin n)
    (hc : Fintype.card ι = n - D.card) :
    univ.image (extended D f) = univ ↔ univ.image f = Dᶜ := by
  rw [extended_image]
  constructor
  · intro h
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      have he : x ∈ univ.image f ∪ D := by rw [h]; simp
      exact (mem_union.mp he).resolve_right (mem_compl.mp hx)
    · exact card_image_le.trans (by rw [card_univ, hc, card_compl, Fintype.card_fin])
  · intro h
    rw [h]
    ext x
    simp [or_comm, em]

theorem extended_card (D : Finset (Fin n)) (hc : Fintype.card ι = n - D.card) :
    Fintype.card (ι ⊕ D) = n := by
  have hh : D.card ≤ n := by simpa using card_le_univ D
  rw [Fintype.card_sum, Fintype.card_coe, hc, Nat.sub_add_cancel hh]

theorem letter_eq (hn : 0 < n) (z : Vec (Fin n)) (x : Fin n) :
    letter z x = (n : ℂ) * (z x / (√(n : ℝ) : ℂ)) := by
  have hh := Laws.root_ne hn
  rw [letter, ← Laws.root_sq n]
  field_simp

theorem extended_product (hn : 0 < n) (D : Finset (Fin n)) (f : ι → Fin n) :
    appendLetters D (wordProduct f) = fun z => (n : ℂ)^D.card * wordProduct (extended D f) z := by
  funext z
  rw [appendLetters, prod_subtype D (p := fun j => j ∈ D) (fun _ => Iff.rfl) (letter z)]
  conv_rhs => rw [wordProduct, Fintype.prod_sum_type]
  simp only [extended, Sum.elim_inl, Sum.elim_inr, letter_eq hn, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_coe, wordProduct]
  ring

theorem reading_scale (a : ℂ) (G : Vec (Fin n) → ℂ) :
    reading (fun z => a * G z) = a * reading G := by
  simp only [reading, original, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

theorem reading_bracket (G : Vec (Fin n) → ℂ) :
    reading G = Localization.bracket (n - (∅ : Finset (Fin n)).card) G (Laws.test ∅) := by
  have he : Laws.test (∅ : Finset (Fin n)) = blockTest := by
    funext z
    simp [Laws.test, blockTest]
  rw [he, reading, Localization.bracket, Fintype.card_fin, card_empty, Nat.sub_zero]

theorem ratio_cancel (hn : 0 < n) (D : Finset (Fin n)) :
    ratio D * ((n : ℂ)^D.card * (1 / (n.factorial : ℂ))) =
      1 / ((n - D.card).factorial : ℂ) := by
  have hh : D.card ≤ n := by simpa using card_le_univ D
  have he : ((n - D.card).factorial : ℂ) * (n.descFactorial D.card : ℂ) = n.factorial :=
    by exact_mod_cast Nat.factorial_mul_descFactorial hh
  have hp : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hg : ((n - D.card).factorial : ℂ) ≠ 0 :=
    by exact_mod_cast Nat.factorial_ne_zero (n - D.card)
  rw [ratio, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hp)]
  field_simp
  simpa only [mul_comm] using he

theorem word_transfer (hn : 0 < n) (D : Finset (Fin n)) (f : ι → Fin n)
    (hc : Fintype.card ι = n - D.card) :
    Localization.bracket (n - D.card) (wordProduct f) (Laws.test D) =
      ratio D * reading (appendLetters D (wordProduct f)) := by
  have hi : Fintype.card (ι ⊕ D) = n - (∅ : Finset (Fin n)).card := by
    rw [extended_card D hc, card_empty, Nat.sub_zero]
  rw [word_read hn D f hc, extended_product hn, reading_scale, reading_bracket,
    word_read hn ∅ (extended D f) hi, compl_empty, card_empty, Nat.sub_zero]
  simp only [extended_univ D f hc]
  split
  · exact (ratio_cancel hn D).symm
  · simp

end

end SteinerMatchings.Reading
