module

public import RainbowMatchings.Multiplier.Polynomials

@[expose] public section

/-! Exponential majorants for any fixed coefficient polynomial. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Polynomial

namespace OrderPoly

theorem power_majorant (k : ℕ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ j : ℕ, (j:ℝ)^k ≤ U * 2^j := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  obtain ⟨U,hU⟩ := ht.bddAbove_range
  refine ⟨max U 0,le_max_right _ _,fun j => ?_⟩
  have h : (j:ℝ)^k * (1/2:ℝ)^j ≤ U := hU ⟨j,rfl⟩
  rw [div_pow,one_pow,← mul_div_assoc,mul_one] at h
  exact (div_le_iff₀ (by positivity)).mp (h.trans (le_max_left _ _))

theorem majorant (P : Polynomial ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ j : ℕ, |P.eval (j:ℝ)| ≤ U * 2^j := by
  choose T hT he using power_majorant
  refine ⟨∑ k ∈ range (P.natDegree+1), |P.coeff k| * T k,
    sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hT k),?_⟩
  intro j
  rw [eval_eq_sum_range,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)^k),mul_assoc]
  exact mul_le_mul_of_nonneg_left (he k j) (abs_nonneg _)

theorem last_coefficients (h : ℕ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ (j : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 →
    |p (h+1) j - p (h+1) (j+1) + t * (B j * p h (j+1))| ≤ U * 2^j := by
  obtain ⟨P,_,hP⟩ := interpolated (h+1)
  obtain ⟨Q,_,hQ⟩ := interpolated h
  obtain ⟨U,hU,hu⟩ := majorant (P - liftIndex P)
  obtain ⟨V,hV,hv⟩ := majorant (rightFactor * liftIndex Q)
  refine ⟨U+V,by positivity,?_⟩
  intro j t ht ht'
  have ha := hu j
  have hb := hv j
  rw [eval_sub,lift_eval,hP,hP] at ha
  rw [eval_mul,lift_eval,hQ,right_eval] at hb
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_mul,abs_of_nonneg ht]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans hb

end OrderPoly

end

end RainbowMatchings
