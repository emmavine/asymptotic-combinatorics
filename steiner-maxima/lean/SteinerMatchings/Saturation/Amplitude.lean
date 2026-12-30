module

public import SteinerMatchings.Saturation.Cost

@[expose] public section

/-! Quantitative control of every amplitude by their product. -/

namespace SteinerMatchings.Saturation

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Laws Directions
open scoped Real

variable {d n k r : ℕ} {w : Table d n} {v : Vec (Fin n)} {ε : ℝ}
variable {E : System n} {η γ δ : ℝ}

theorem modulus_nonneg (v : Vec (Fin n)) : 0 ≤ modulusProduct v :=
  prod_nonneg fun _ _ => amplitude_nonneg _ _

theorem modulus_exp (v : Vec (Fin n)) :
    modulusProduct v ≤ Real.exp (∑ x, (amplitude v x - 1)) := by
  rw [modulusProduct, Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => amplitude_nonneg _ _)
  intro x _
  linarith [Real.add_one_le_exp (amplitude v x - 1)]

theorem square_deviation (hv : energy v = 1) :
    (∑ x, (amplitude v x - 1)) + (∑ x, (amplitude v x - 1)^2) / 2 = 0 := by
  have he (x : Fin n) : (amplitude v x - 1)^2 = amplitude v x ^ 2 - 2 * amplitude v x + 1 := by
    ring
  simp only [he, sum_sub_distrib, sum_add_distrib, sum_amplitude_sq hv, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem modulus_penalty (hv : energy v = 1) :
    modulusProduct v * (1 + (∑ x, (amplitude v x - 1)^2) / 2) ≤ 1 := by
  let a := (∑ x, (amplitude v x - 1)^2) / 2
  calc
    _ ≤ modulusProduct v * Real.exp a :=
      mul_le_mul_of_nonneg_left (by rw [add_comm]; exact Real.add_one_le_exp a) (modulus_nonneg v)
    _ ≤ Real.exp (∑ x, (amplitude v x - 1)) * Real.exp a :=
      mul_le_mul_of_nonneg_right (modulus_exp v) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, show (∑ x, (amplitude v x - 1)) + a = 0 from
        square_deviation hv, Real.exp_zero]

theorem modulus_le (hv : energy v = 1) : modulusProduct v ≤ 1 := by
  have hh : 0 ≤ ∑ x, (amplitude v x - 1)^2 := sum_nonneg fun _ _ => sq_nonneg _
  exact (le_mul_of_one_le_right (modulus_nonneg v) (by linarith)).trans (modulus_penalty hv)

theorem point_deviation (hv : energy v = 1) (hm : Margin d η γ)
    (hz : 1 - 2 * γ ≤ modulusProduct v) (x : Fin n) :
    (amplitude v x - 1)^2 ≤ 8 * γ := by
  let s := ∑ x, (amplitude v x - 1)^2
  have hs : (amplitude v x - 1)^2 ≤ s :=
    single_le_sum (f := fun z => (amplitude v z - 1)^2) (fun _ _ => sq_nonneg _) (mem_univ x)
  have he : 1 / 2 ≤ modulusProduct v := by linarith [hm.small]
  have hh : 0 ≤ s := (sq_nonneg _).trans hs
  have hc : modulusProduct v * (1 + s / 2) ≤ 1 := modulus_penalty hv
  linarith [mul_le_mul_of_nonneg_right he hh]

theorem purity_nonneg (v : Vec (Fin n)) : 0 ≤ purity v :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

theorem purity_le (hn : 0 < n) (v : Vec (Fin n)) : purity v ≤ 1 := by
  rw [purity, div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n), one_mul]
  exact (norm_sum_le _ _).trans_eq (by simp [norm_pow, phase_unit])

theorem base_nonneg (hv : Peak w (1/4) v) : 0 ≤ base w v := by
  have hp : 0 ≤ value w v := by linarith [hv.high]
  unfold base
  exact mul_nonneg hp (add_nonneg zero_le_one (div_nonneg (pairCount_nonneg d) (Nat.cast_nonneg _)))

theorem charge_norm (hv : Peak w (1/4) v) (k : ℕ) :
    ‖charge w k v‖ = base w v ^ k * modulusProduct v * purity v := by
  change ‖((base w v : ℝ) : ℂ)^k * (∏ x, conj (Directions.scaled v x)) *
    ((∑ x, Directions.phase v x ^ 2) / (n : ℂ))‖ = _
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (base_nonneg hv), norm_prod, norm_div, Complex.norm_natCast]
  simp only [Complex.norm_conj, modulusProduct, Directions.amplitude, purity]

end

end SteinerMatchings.Saturation
