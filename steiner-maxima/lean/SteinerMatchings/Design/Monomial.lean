module

public import SteinerMatchings.Design.Reduction
public import NearTransversals.ComplexMoment

@[expose] public section

/-! Gaussian reading of a word against a test with deleted coordinates. -/

namespace SteinerMatchings.Design

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Function MeasureTheory

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Each slot absorbs one inverse square root from the form or the linear factor. -/
def wordProduct (f : ι → Fin n) (z : Vec (Fin n)) : ℂ :=
  ∏ i, z (f i) / (Real.sqrt n : ℂ)

theorem wordProduct_poly (f : ι → Fin n) : Contour.Poly (wordProduct f) := by
  unfold wordProduct
  apply Contour.Poly.prod
  exact fun _ _ => (Contour.Poly.coord _).div_const _

theorem test_poly (D : Finset (Fin n)) : Contour.Poly (Laws.test D) := by
  unfold Laws.test
  apply Contour.Poly.prod
  exact fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _)

def multiplicity (f : ι → Fin n) (j : Fin n) : ℕ :=
  (univ.filter fun i => f i = j).card

/-- One coordinate of the Gaussian integrand. -/
def factor (D : Finset (Fin n)) (j : Fin n) (m : ℕ) (u : ℂ) : ℂ :=
  (u / (Real.sqrt n : ℂ))^m *
    (if j ∈ Dᶜ then (Real.sqrt n : ℂ) * conj u else 1) * Complex.exp (-(u * conj u))

theorem wordProduct_by_point (f : ι → Fin n) (z : Vec (Fin n)) :
    wordProduct f z = ∏ j, (z j / (Real.sqrt n : ℂ))^(multiplicity f j) := by
  rw [wordProduct, ← prod_fiberwise univ f (fun i => z (f i) / (Real.sqrt n : ℂ))]
  apply prod_congr rfl
  intro j _
  rw [multiplicity, ← prod_const]
  exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem test_by_point (D : Finset (Fin n)) (z : Vec (Fin n)) :
    conj (Laws.test D z) = ∏ j, if j ∈ Dᶜ then (Real.sqrt n : ℂ) * conj (z j) else 1 := by
  rw [Laws.test, map_prod, ← prod_filter]
  rw [show univ.filter (fun j => j ∈ Dᶜ) = Dᶜ by ext; simp]
  simp [map_mul]

theorem factorization (f : ι → Fin n) (D : Finset (Fin n)) :
    (∫ z, original (wordProduct f) (Laws.test D) z) =
      ∏ j, ∫ u, factor D j (multiplicity f j) u := by
  have he (z : Vec (Fin n)) : original (wordProduct f) (Laws.test D) z =
      ∏ j, factor D j (multiplicity f j) (z j) := by
    rw [original, wordProduct_by_point, test_by_point, ← sum_neg_distrib, Complex.exp_sum,
      ← prod_mul_distrib, ← prod_mul_distrib]
    rfl
  simp only [he]
  exact integral_fintype_prod_volume_eq_prod (fun j => factor D j (multiplicity f j))

theorem factor_missing {D : Finset (Fin n)} {j : Fin n} (hj : j ∈ Dᶜ) :
    (∫ u, factor D j 0 u) = 0 := by
  have he : factor D j 0 = fun u => (Real.sqrt n : ℂ) * monomialKernel 0 u := by
    funext u
    simp [factor, hj, monomialKernel, mul_assoc]
  rw [he, integral_const_mul, kernel_zero (by decide : 0 ≠ 1), mul_zero]

theorem factor_deleted {D : Finset (Fin n)} {j : Fin n} (hj : j ∉ Dᶜ) :
    (∫ u, factor D j 0 u) = (Real.pi : ℂ) := by
  have he : factor D j 0 = fun u => (Real.exp (-1 * ‖u‖^2) : ℂ) := by
    funext u
    rw [factor, if_neg hj, pow_zero, one_mul, one_mul, Complex.mul_conj',
      Complex.ofReal_exp, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  rw [he, integral_complex_ofReal, gaussian_one_mass (by norm_num : (0 : ℝ) < 1), div_one]

theorem factor_present (hn : 0 < n) {D : Finset (Fin n)} {j : Fin n} (hj : j ∈ Dᶜ) :
    (∫ u, factor D j 1 u) = (Real.pi : ℂ) := by
  have hs : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hn : (0 : ℝ) < n)).ne'
  have he : factor D j 1 = monomialKernel 1 := by
    funext u
    rw [factor, if_pos hj, pow_one, ← mul_assoc, div_mul_cancel₀ _ hs, monomialKernel, pow_one]
  rw [he, kernel_one]

theorem no_occurrence {f : ι → Fin n} {j : Fin n} (hj : j ∉ univ.image f) :
    multiplicity f j = 0 := by
  have he : univ.filter (fun i => f i = j) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro i hi h
    exact hj (mem_image.mpr ⟨i, hi, h⟩)
  rw [multiplicity, he, card_empty]

theorem single_occurrence {f : ι → Fin n} (hf : Injective f) {j : Fin n} (hj : j ∈ univ.image f) :
    multiplicity f j = 1 := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hj
  have he : univ.filter (fun j => f j = f i) = {i} := by
    ext j
    simp [hf.eq_iff]
  rw [multiplicity, he, card_singleton]

theorem full_image_injective {f : ι → Fin n} {D : Finset (Fin n)}
    (hc : Fintype.card ι = n - D.card) (he : univ.image f = Dᶜ) : Injective f := by
  apply Set.injOn_univ.mp
  rw [← coe_univ]
  apply card_image_iff.mp
  rw [he, card_compl, card_univ, Fintype.card_fin, hc]

theorem integral_full (hn : 0 < n) {f : ι → Fin n} {D : Finset (Fin n)}
    (hc : Fintype.card ι = n - D.card) (he : univ.image f = Dᶜ) :
    (∫ z, original (wordProduct f) (Laws.test D) z) = (Real.pi : ℂ)^n := by
  have hi := full_image_injective hc he
  rw [factorization]
  refine Eq.trans (b := ∏ _j : Fin n, (Real.pi : ℂ)) ?_ (by simp)
  apply prod_congr rfl
  intro j _
  by_cases hj : j ∈ Dᶜ
  · rw [single_occurrence hi (show j ∈ univ.image f by rw [he]; exact hj)]
    exact factor_present hn hj
  · rw [no_occurrence (show j ∉ univ.image f by rw [he]; exact hj)]
    exact factor_deleted hj

theorem integral_missing {f : ι → Fin n} {D : Finset (Fin n)}
    (hc : Fintype.card ι = n - D.card) (he : univ.image f ≠ Dᶜ) :
    (∫ z, original (wordProduct f) (Laws.test D) z) = 0 := by
  have hs : ¬ Dᶜ ⊆ univ.image f := by
    intro hsub
    apply he
    symm
    apply eq_of_subset_of_card_le hsub
    apply card_image_le.trans
    rw [card_univ, hc, card_compl, Fintype.card_fin]
  obtain ⟨j, hj, hfj⟩ := not_subset.mp hs
  rw [factorization]
  apply prod_eq_zero (mem_univ j)
  rw [no_occurrence hfj]
  exact factor_missing hj

theorem word_read (hn : 0 < n) (D : Finset (Fin n)) (f : ι → Fin n)
    (hc : Fintype.card ι = n - D.card) :
    Localization.bracket (n - D.card) (wordProduct f) (Laws.test D) =
      if univ.image f = Dᶜ then (1 : ℂ) / (n - D.card).factorial else 0 := by
  rw [Localization.bracket, Fintype.card_fin]
  split_ifs with he
  · have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [integral_full hn hc he]
    field_simp
  · rw [integral_missing hc he, zero_div]

end

end SteinerMatchings.Design
