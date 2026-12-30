module

public import SteinerMatchings.Reading.Forms

@[expose] public section

/-! Transferring orthogonal words and reading powers on the axis. -/

namespace SteinerMatchings.Reading

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Sectors
open scoped Real

variable {n M : ℕ} {β : ℝ} {D T : Finset (Fin n)} {v : Vec (Fin n)} {ι : Type}

open Design

def mixed (D : Finset (Fin n)) (v : Vec (Fin n)) (s : Finset ι) (f : ι → Fin n) :
    (s ⊕ Fin (n - D.card - s.card)) → Fin n → ℂ :=
  Sum.elim (fun i => crossCoefficients v (f i.val)) (fun _ => axialCoefficients v)

theorem mixed_product (hn : 0 < n) (D : Finset (Fin n)) (v : Vec (Fin n))
    (s : Finset ι) (f : ι → Fin n) :
    productForm (mixed D v s f) = word (n - D.card) v s f := by
  funext z
  rw [productForm, Fintype.prod_sum_type]
  simp only [mixed, Sum.elim_inl, Sum.elim_inr, cross_linear hn, axial_linear hn,
    prod_const, card_univ, Fintype.card_fin, word]
  rw [prod_subtype s (p := fun j => j ∈ s) (fun _ => Iff.rfl) (fun i => Sectors.cross v z (f i))]

theorem transfer : Transfer := by
  intro n hn D v ι s f hs
  rw [← mixed_product hn D v s f]
  apply transfer_form hn
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  omega

theorem axis_coefficient (D : Finset (Fin n)) (a : Fin n → ℂ) (f : Fin (n - D.card) → Fin n)
    (hf : univ.image f = Dᶜ) : coefficient (fun _ => a) f = ∏ x ∈ Dᶜ, a x := by
  have hi := full_image_injective (Fintype.card_fin _) hf
  rw [← hf, prod_image hi.injOn]
  rfl

theorem axis_product (hn : 0 < n) (D : Finset (Fin n)) (a : Fin n → ℂ) :
    Localization.bracket (n - D.card) (fun z => linearForm a z ^ (n - D.card)) (Laws.test D) =
      ∏ x ∈ Dᶜ, a x := by
  let m := n - D.card
  let A := fun _ : Fin m => a
  have he : productForm A = fun z => linearForm a z ^ (n - D.card) := by
    funext z
    simp [A, m, productForm]
  have hc : Dᶜ.card = m := by rw [card_compl, Fintype.card_fin]
  let S := univ.filter (fun f : Fin m → Fin n => univ.image f = Dᶜ)
  have hs : S.card = m.factorial := ordering_count Dᶜ hc
  rw [← he, productForm_read]
  refine Eq.trans (b := ∑ f : Fin m → Fin n, if univ.image f = Dᶜ then
    (∏ x ∈ Dᶜ, a x) * (1 / (m.factorial : ℂ)) else 0) ?_ ?_
  · refine sum_congr ?_ ?_
    · ext x
      simp
    intro f _
    rw [word_read hn D f (Fintype.card_fin m)]
    split_ifs with h
    · rw [show coefficient A f = ∏ x ∈ Dᶜ, a x from axis_coefficient D a f h]
    · rw [mul_zero]
  rw [← sum_filter, sum_const, hs, nsmul_eq_mul]
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp

theorem axial_read : Sectors.AxisValue := by
  intro n hn D v
  simpa only [axial_linear hn, axialCoefficients] using axis_product hn D (axialCoefficients v)

end

end SteinerMatchings.Reading
