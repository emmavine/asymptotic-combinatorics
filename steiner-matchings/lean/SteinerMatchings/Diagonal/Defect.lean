module

public import SteinerMatchings.Diagonal.Distinct

@[expose] public section

/-! Uniform control of the signed double sum, including zeros of the direction. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

theorem Control.sum_slip_le (h : Control v K) (S : Finset (Fin n)) (f : Fin n → ℂ)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ i ∈ S, ‖f i‖ ≤ B) :
    ‖∑ i ∈ S, slip v i * f i‖ ≤ K * B := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.slip_sum S) hb)
  rw [sum_mul]
  exact sum_le_sum fun i hi => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)

theorem Control.single_bound (h : Control v K) (S : Finset (Fin n)) :
    ‖singleFree v S‖ ≤ (2*K+Sᶜ.card) * Real.exp K := by
  rw [single_expansion]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hm := mul_le_mul (h.phaseSum_le S) (h.product_bound S) (norm_nonneg _)
    (add_nonneg h.nonneg (Nat.cast_nonneg _))
  have hs := h.sum_slip_le S (fun i => product v (S.erase i))
    (Real.exp_pos K).le (fun _ _ => h.product_bound _)
  exact (add_le_add hm hs).trans_eq (by ring)

theorem erased_compl_le (hs : Sᶜ.card ≤ J) (hi : x ∈ S) :
    ((S.erase x)ᶜ.card : ℝ) ≤ J+1 := by
  have he : (S.erase x)ᶜ.card ≤ J+1 := by
    rw [card_compl, Fintype.card_fin, card_erase_of_mem hi]
    rw [card_compl, Fintype.card_fin] at hs
    omega
  exact_mod_cast he

theorem Control.error_term (h : Control v K) (hs : Sᶜ.card ≤ J) (hi : x ∈ S) :
    ‖phaseSum v (S.erase x) * product v (S.erase x) + singleFree v (S.erase x)‖ ≤
      (K+J+1) * Real.exp K + (2*K+J+1) * Real.exp K := by
  have he := erased_compl_le hs hi
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply add_le_add
  · have hh := h.nonneg
    exact mul_le_mul ((h.phaseSum_le _).trans (by linarith)) (h.product_bound _)
      (norm_nonneg _) (by positivity)
  · exact (h.single_bound _).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

theorem Control.double_bound (h : Control v K) (hs : Sᶜ.card ≤ J) :
    ‖doubleFree v S + product v S * squareSum v univ‖ ≤ losses J K := by
  have hj : (Sᶜ.card:ℝ) ≤ J := by exact_mod_cast hs
  have hp := h.nonneg
  rw [double_expansion, losses]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    apply mul_le_mul _ (h.product_bound S) (norm_nonneg _) (by positivity)
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((h.phaseSum_le S).trans
      (by linarith)) _) ((squareSum_bound _ _).trans hj)
  · exact h.sum_slip_le S _ (by positivity) (fun _ hi => h.error_term hs hi)

end

end SteinerMatchings.Diagonal
