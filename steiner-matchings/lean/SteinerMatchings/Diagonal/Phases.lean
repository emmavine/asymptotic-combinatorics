module

public import SteinerMatchings.Diagonal.Reduction

@[expose] public section

/-! Products, phase sums and absolute deviations on arbitrary subsets. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

def phaseSum (v : Vec (Fin n)) (S : Finset (Fin n)) : ℂ :=
  ∑ x ∈ S, Directions.phase v x

def slip (v : Vec (Fin n)) (i : Fin n) : ℂ := 1 - (amplitude v i : ℂ)

theorem slip_norm (v : Vec (Fin n)) (i : Fin n) : ‖slip v i‖ = |amplitude v i - 1| := by
  rw [slip, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm]

theorem slip_defect (v : Vec (Fin n)) (i : Fin n) :
    ‖slip v i‖ ≤ Words.defect (Directions.scaled v i) := by
  rw [slip_norm, Words.defect]
  change |amplitude v i - 1| ≤ |amplitude v i ^ 2 - 1|
  have ha := Saturation.amplitude_nonneg v i
  rw [show amplitude v i ^ 2 - 1 = (amplitude v i - 1) * (amplitude v i + 1) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ amplitude v i + 1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

theorem Control.slip_sum (h : Control v K) (S : Finset (Fin n)) :
    ∑ i ∈ S, ‖slip v i‖ ≤ K := by
  apply (sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans
  exact (sum_le_sum (fun i _ => slip_defect v i)).trans h.total

theorem Control.product_bound (h : Control v K) (S : Finset (Fin n)) :
    ‖product v S‖ ≤ Real.exp K := by
  rw [product, norm_prod]
  apply le_trans _ (Real.exp_le_exp.mpr (h.slip_sum S))
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro x _
  rw [Complex.norm_conj, slip_norm]
  change amplitude v x ≤ _
  linarith [Real.add_one_le_exp |amplitude v x - 1|, le_abs_self (amplitude v x - 1)]

theorem phaseSum_bound (v : Vec (Fin n)) (S : Finset (Fin n)) :
    ‖phaseSum v S‖ ≤ S.card :=
  (norm_sum_le _ _).trans_eq (by simp [Saturation.phase_unit])

theorem squareSum_bound (v : Vec (Fin n)) (S : Finset (Fin n)) :
    ‖squareSum v S‖ ≤ S.card :=
  (norm_sum_le _ _).trans_eq (by simp [norm_pow, Saturation.phase_unit])

theorem Control.phaseSum_univ (h : Control v K) : ‖phaseSum v univ‖ ≤ K := by
  have he : phaseSum v univ = ∑ x, (Directions.phase v x - Directions.scaled v x) := by
    rw [sum_sub_distrib, Saturation.sum_scaled_zero h.centered, sub_zero, phaseSum]
  rw [he]
  apply (norm_sum_le _ _).trans
  simpa only [Saturation.phase_distance, slip_norm] using h.slip_sum univ

theorem Control.phaseSum_le (h : Control v K) (S : Finset (Fin n)) :
    ‖phaseSum v S‖ ≤ K + Sᶜ.card := by
  have he : phaseSum v S = phaseSum v univ - phaseSum v Sᶜ := by
    rw [eq_sub_iff_add_eq]
    exact sum_add_sum_compl _ _
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add h.phaseSum_univ (phaseSum_bound _ _))

theorem Control.target_le (h : Control v K) (hn : 0 < n) (S : Finset (Fin n)) :
    ‖target v S‖ ≤ Real.exp K := by
  rw [target, norm_mul, norm_div, Complex.norm_natCast]
  apply (mul_le_of_le_one_right (norm_nonneg _) _).trans (h.product_bound S)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n), one_mul]
  simpa using squareSum_bound v univ

end

end SteinerMatchings.Diagonal
