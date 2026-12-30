module

public import SteinerMatchings.Diagonal.Reduction

@[expose] public section

/-! An absolute bound on the total variation of the change in the axial coefficients. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

theorem Control.fourth_error (h : Control v K) (hn : 0 < n) :
    (n:ℝ) * |fourth v - 1| ≤ 5*K := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (n:ℝ) * (fourth v - 1) = ∑ i, (amplitude v i ^ 4 - 1) := by
    rw [fourth, mul_sub, mul_div_cancel₀ _ hn'.ne', mul_one, sum_sub_distrib]
    simp
  rw [← abs_of_pos hn', ← abs_mul, he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h.total (by norm_num : (0:ℝ) ≤ 5))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have ha := h.upper i
  have hb := Saturation.amplitude_nonneg v i
  rw [show amplitude v i ^ 4 - 1 = (amplitude v i ^ 2 + 1) * (amplitude v i ^ 2 - 1) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ amplitude v i ^ 2 + 1)]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)

theorem Control.correction_le (h : Control v K) (i : Fin n) :
    ‖correction v i‖ ≤ 4 * Words.defect (Directions.scaled v i) + 2 * |fourth v - 1| := by
  rw [correction, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 2 * (|2 * (amplitude v i ^ 2 - 1)| + |fourth v - 1|) :=
      mul_le_mul (h.upper i) (abs_sub _ _) (abs_nonneg _) (by norm_num)
    _ = _ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), Words.defect, Directions.amplitude]
      ring

theorem Control.correction_sum (h : Control v K) (hn : 0 < n) (S : Finset (Fin n)) :
    ∑ i ∈ S, ‖correction v i‖ ≤ 14*K := by
  apply (sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans
  apply (sum_le_sum (s := univ) (fun i _ => h.correction_le i)).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [h.total, h.fourth_error hn]

end

end SteinerMatchings.Diagonal
