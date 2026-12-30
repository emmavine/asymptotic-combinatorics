module

public import SteinerMatchings.Reading.Extension

@[expose] public section

/-! Finite expansion of an arbitrary product of the required number of linear forms. -/

namespace SteinerMatchings.Reading

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Sectors
open scoped Real

variable {n M : ℕ} {β : ℝ} {D T : Finset (Fin n)} {v : Vec (Fin n)} {ι : Type}

open Design

variable [Fintype ι]

def linearForm (a : Fin n → ℂ) (z : Vec (Fin n)) : ℂ :=
  ∑ x, a x * (z x / (√(n : ℝ) : ℂ))

def productForm (A : ι → Fin n → ℂ) (z : Vec (Fin n)) : ℂ :=
  ∏ i, linearForm (A i) z

def coefficient (A : ι → Fin n → ℂ) (f : ι → Fin n) : ℂ := ∏ i, A i (f i)

theorem productForm_expand (A : ι → Fin n → ℂ) :
    productForm A = fun z => ∑ f : ι → Fin n, coefficient A f * wordProduct f z := by
  funext z
  unfold productForm linearForm
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun f _ => by rw [prod_mul_distrib]; rfl

theorem productForm_read (D : Finset (Fin n)) (A : ι → Fin n → ℂ) :
    Localization.bracket (n - D.card) (productForm A) (Laws.test D) =
      ∑ f : ι → Fin n, coefficient A f *
        Localization.bracket (n - D.card) (wordProduct f) (Laws.test D) := by
  rw [productForm_expand]
  exact bracket_sum _ wordProduct (coefficient A) (fun f _ => wordProduct_poly f)
    (Design.test_poly D) _

theorem appendLetters_poly (D : Finset (Fin n)) (f : ι → Fin n) :
    Contour.Poly (appendLetters D (wordProduct f)) := by
  unfold appendLetters
  apply Contour.Poly.mul (wordProduct_poly _)
  apply Contour.Poly.prod
  exact fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _)

theorem appendLetters_read (D : Finset (Fin n)) (A : ι → Fin n → ℂ) :
    reading (appendLetters D (productForm A)) =
      ∑ f : ι → Fin n, coefficient A f * reading (appendLetters D (wordProduct f)) := by
  let G := fun f : ι → Fin n => appendLetters D (wordProduct f)
  have he : appendLetters D (productForm A) = fun z => ∑ f, coefficient A f * G f z := by
    funext z
    simp only [productForm_expand, appendLetters, sum_mul, mul_assoc, G]
  rw [he, reading_sum _ G _ (fun f _ => appendLetters_poly D f)]

theorem transfer_form (hn : 0 < n) (D : Finset (Fin n)) (A : ι → Fin n → ℂ)
    (hc : Fintype.card ι = n - D.card) :
    Localization.bracket (n - D.card) (productForm A) (Laws.test D) =
      ratio D * reading (appendLetters D (productForm A)) := by
  rw [productForm_read, appendLetters_read, mul_sum]
  exact sum_congr rfl fun f _ => by rw [word_transfer hn D f hc, mul_left_comm]

def axialCoefficients (v : Vec (Fin n)) (x : Fin n) : ℂ := conj (Directions.scaled v x)

theorem axial_linear (hn : 0 < n) (v z : Vec (Fin n)) :
    linearForm (axialCoefficients v) z = herm v z := by
  have hs := Laws.root_ne hn
  rw [linearForm, herm]
  apply sum_congr rfl
  intro x _
  rw [axialCoefficients, Directions.scaled, map_mul, Complex.conj_ofReal]
  field_simp

def crossCoefficients (v : Vec (Fin n)) (i x : Fin n) : ℂ :=
  (if i = x then (n : ℂ) else 0) - Directions.scaled v i * axialCoefficients v x

theorem cross_linear (hn : 0 < n) (v z : Vec (Fin n)) (i : Fin n) :
    linearForm (crossCoefficients v i) z = Sectors.cross v z i := by
  have he : Sectors.cross v z i = letter z i - Directions.scaled v i * herm v z := by
    rw [Sectors.cross, across_apply, letter, Directions.scaled]
    ring
  rw [he, ← axial_linear hn v z, letter_eq hn]
  simp only [linearForm, crossCoefficients, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true, mul_assoc, ← mul_sum]

end

end SteinerMatchings.Reading
