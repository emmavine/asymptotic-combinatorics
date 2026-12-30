module

public import SteinerMatchings.Design.Monomial

@[expose] public section

/-! Expansion of the power of the completed form and square-free extraction. -/

namespace SteinerMatchings.Design

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Function MeasureTheory

variable {d n k h : ℕ}

theorem bracket_sum {ι : Type*} (s : Finset ι) (G : ι → Vec (Fin n) → ℂ) (a : ι → ℂ)
    (hG : ∀ i ∈ s, Contour.Poly (G i)) {P : Vec (Fin n) → ℂ} (hP : Contour.Poly P) (m : ℕ) :
    Localization.bracket m (fun z => ∑ i ∈ s, a i * G i z) P =
      ∑ i ∈ s, a i * Localization.bracket m (G i) P := by
  have he : original (fun z => ∑ i ∈ s, a i * G i z) P =
      fun z => ∑ i ∈ s, a i * original (G i) P z := by
    funext z
    simp only [original, sum_mul, mul_assoc]
  unfold Localization.bracket
  rw [he, integral_finsetSum s (f := fun i z => a i * original (G i) P z)
    (fun i hi => (original_integrable (hG i hi) hP).const_mul _), sum_div]
  exact sum_congr rfl fun _ _ => by rw [integral_const_mul, mul_div_assoc]

theorem form_expansion (w : Laws.Table d n) (z : Vec (Fin n)) :
    Laws.form w z = ∑ x, (w x : ℂ) * wordProduct x z := by
  rw [Laws.form, Laws.evaluate]
  apply sum_congr rfl
  intro x _
  rw [Laws.coefficient, wordProduct, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    Complex.ofReal_pow]
  ring

theorem joint_product (v : Fin k → Word d n) (u : Word h n) (z : Vec (Fin n)) :
    wordProduct (joint v u) z = (∏ i, wordProduct (v i) z) * wordProduct u z := by
  rw [wordProduct, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

theorem power_expansion (w : Laws.Table d n) (k h : ℕ) :
    Laws.power w k h = fun z =>
      ∑ p : (Fin k → Word d n) × Word h n, ((∏ i, w (p.1 i) : ℝ) : ℂ) *
        wordProduct (joint p.1 p.2) z := by
  funext z
  rw [Laws.power, form_expansion, Laws.linear, Fintype.sum_pow, Fintype.sum_pow,
    sum_mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [prod_mul_distrib, Complex.ofReal_prod, joint_product, mul_assoc]
  rfl

theorem slots_card (D : Finset (Fin n)) (hk : d * k + h + D.card = n) :
    Fintype.card (Slots d k h) = n - D.card := by
  simp only [Slots, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm k d]
  omega

theorem integrated (w : Laws.Table d n) (hn : 0 < n) (D : Finset (Fin n))
    (hk : d * k + h + D.card = n) : Integrated w D k h := by
  unfold Integrated
  rw [power_expansion, bracket_sum (ι := (Fin k → Word d n) × Word h n) univ
    (fun p => wordProduct (joint p.1 p.2)) (fun p => ((∏ i, w (p.1 i) : ℝ) : ℂ))
    (fun _ _ => wordProduct_poly _) (test_poly D) (n - D.card), Fintype.sum_prod_type]
  simp only [mass, sum_div, Complex.ofReal_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [word_read hn D (joint v u) (slots_card D hk), retained]
  split <;> simp [Complex.ofReal_div, div_eq_mul_inv]

end

end SteinerMatchings.Design
