module

public import RuskeySavage.Foundations.FiniteProbability

@[expose] public section

/-!
# Expectation of a product
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace RuskeySavage

open Finset

namespace ProductExpectations

section Rounding

open Classical

lemma expect_prod_on (P : FinProd) (φ : ∀ i, P.Ω i → ℝ) (T : Finset P.ι) :
    P.expect (fun ω => ∏ k ∈ T, φ k (ω k)) = ∏ k ∈ T, ∑ a, P.p k a * φ k a := by
  have h := Fintype.prod_sum (fun k (a : P.Ω k) => P.p k a * (if k ∈ T then φ k a else 1))
  have e1 : ∀ k, ∑ a, P.p k a * (if k ∈ T then φ k a else 1) =
      if k ∈ T then ∑ a, P.p k a * φ k a else 1 := by
    intro k
    split_ifs
    · rfl
    · simp [P.p_sum]
  simp only [e1] at h
  rw [prod_ite_mem, univ_inter] at h
  rw [h]
  unfold FinProd.expect FinProd.weight
  refine sum_congr rfl fun ω _ => ?_
  show (∏ i, P.p i (ω i)) * ∏ k ∈ T, φ k (ω k) = _
  have : ∏ k ∈ T, φ k (ω k) = ∏ k, (if k ∈ T then φ k (ω k) else 1) := by
    rw [prod_ite_mem, univ_inter]
  rw [this, ← prod_mul_distrib]

lemma expect_coord1 (P : FinProd) (φ : ∀ i, P.Ω i → ℝ) (i : P.ι) :
    P.expect (fun ω => φ i (ω i)) = ∑ a, P.p i a * φ i a := by
  have := expect_prod_on P φ {i}
  simpa using this

end Rounding

end ProductExpectations

end RuskeySavage
