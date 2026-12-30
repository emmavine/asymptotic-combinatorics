module

public import SteinerMaxima.Read.Plain

@[expose] public section

/-! Reading one extra coordinate against a deletion test. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour SteinerMatchings SteinerMatchings.Directions SteinerMatchings.Localization SteinerMatchings.Design Shift Tensor

namespace Read

variable {n : ℕ}
variable {v : Vec (Fin n)} {m q : ℕ} {P Q : Vec (Fin n) → ℂ} {H : Site n}

variable {ι : Type} [Fintype ι] {x : Fin n}

lemma image_ins (x : Fin n) (f : ι → Fin n) :
    univ.image (insertLetter x f) = insert x (univ.image f) := by
  ext i
  simp only [mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨(_|j), rfl⟩
    · exact .inl rfl
    · exact .inr ⟨j,rfl⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨.inl (),rfl⟩
  · exact ⟨.inr j,rfl⟩

lemma full_ins (hm : H.card + (m+1) = n) (f : ι → Fin n) (hc : Fintype.card ι = m) :
    univ.image (insertLetter x f) = Hᶜ ↔ x ∉ H ∧ univ.image f = (insert x H)ᶜ := by
  rw [image_ins]
  have hcard : Hᶜ.card = m+1 := by rw [card_compl, Fintype.card_fin]; omega
  have he : (insert x H)ᶜ = (Hᶜ).erase x := by ext i; simp [not_or, and_comm]
  rw [he]
  constructor
  · intro h
    have hx : x ∈ Hᶜ := h ▸ mem_insert_self _ _
    have hl : (univ.image f).card ≤ m := card_image_le.trans (by rw [card_univ,hc])
    have hn : x ∉ univ.image f := by
      intro hx'
      rw [insert_eq_of_mem hx'] at h
      rw [h] at hl
      omega
    exact ⟨mem_compl.mp hx, by rw [← h, erase_insert hn]⟩
  rintro ⟨hx,h⟩
  rw [h, insert_erase (mem_compl.mpr hx)]

lemma basis_read (hn : 0 < n) (hm : H.card + (m+1) = n)
    (f : ι → Fin n) (hc : Fintype.card ι = m) (x : Fin n) :
    bracket (m+1) (fun z => scaled z x * wordProduct f z) (Laws.test H) =
      if x ∈ H then 0 else
        (n:ℂ)/((m:ℂ)+1) * bracket m (wordProduct f) (Laws.test (insert x H)) := by
  have h₁ : Fintype.card (Unit ⊕ ι) = n-H.card := by
    rw [Fintype.card_sum, Fintype.card_unit,hc]; omega
  have he := word_read hn H (insertLetter x f) h₁
  simp only [show n-H.card=m+1 by omega, full_ins hm f hc] at he
  rw [insert_eq hn, Sectors.bracket_scale, he]
  by_cases hx : x ∈ H
  · simp [hx]
  have h₂ : n-(insert x H).card=m := by rw [card_insert_of_notMem hx]; omega
  have he' := word_read hn (insert x H) f (hc.trans h₂.symm)
  rw [h₂] at he'
  simp only [he', hx, not_false_eq_true, true_and, if_false]
  split
  · rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div]
    ring
  · simp

end Read

end

end SteinerMaxima
