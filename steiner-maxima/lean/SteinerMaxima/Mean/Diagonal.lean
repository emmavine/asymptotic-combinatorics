module

public import SteinerMaxima.Mean.Comparison

@[expose] public section

/-! The repeated pair gives the diagonal correction. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned FreeRows

namespace Mean

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {W : Weights n} {e c τ : ℝ} {H : Site n}

def Diagonal (u : Phase n) (t : Table n) (τ c : ℝ) : Prop :=
  ∀ x, two t x x = -((c*(1-τ)/n : ℝ) : ℂ) * (conj (u x))^2

lemma Diagonal.exact (h : Diagonal u t τ c) :
    correction u t = ((c*(1-τ)/n * ∑ i, ‖u i‖^4 : ℝ) : ℂ) := by
  rw [correction, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [h, Complex.ofReal_mul, Complex.ofReal_pow, show (4:ℕ) = 2*2 by rfl, pow_mul,
    ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

lemma Diagonal.bound (h : Diagonal u t τ c) (hm : Control u t τ)
    (ht : τ ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 6) (hn : 0 < n) :
    ‖correction u t - (c:ℂ)‖ ≤ 246*τ := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hτ := hm.pos
  have ha (x : Fin n) : |‖u x‖^4 - ‖u x‖^2| ≤ 4 * |delta u x| := by
    rw [show ‖u x‖^4 - ‖u x‖^2 = -(‖u x‖^2 * delta u x) by unfold delta; ring,
      abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith [hm.bounded x, norm_nonneg (u x)]
  have he : |(∑ x, ‖u x‖^4) - (n:ℝ)| ≤ 4 * (10*n*τ) := by
    rw [show (∑ x, ‖u x‖^4) - (n:ℝ) = (∑ x, ‖u x‖^4) - ∑ x, ‖u x‖^2 by rw [hm.unit]]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => ha x)).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hm.total (by norm_num)
  rw [h.exact, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [show c*(1-τ)/n * (∑ i, ‖u i‖^4) - c =
      c*(1-τ)/n * ((∑ i, ‖u i‖^4) - (n:ℝ)) - c*τ by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  have h₀ : 0 ≤ 1-τ := sub_nonneg.mpr ht
  have h₁ : c*(1-τ)/n ≤ 6/(n:ℝ) := div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right hc (by linarith)).trans hc') hn'.le
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c*(1-τ)/n),
    abs_of_nonneg (by positivity : 0 ≤ c*τ)]
  refine (add_le_add (mul_le_mul h₁ he (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right hc' hτ)).trans ?_
  exact le_of_eq (by field_simp; ring)

end Mean

end

end SteinerMaxima
