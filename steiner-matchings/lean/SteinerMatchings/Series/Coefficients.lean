module

public import SteinerMatchings.Series
public import SteinerMatchings.Saturation.Amplitude
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Damping of the selected coefficients and exact binomial identities. -/

namespace SteinerMatchings.Series

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Directions Rows
open Real

variable {d n r k j : ℕ} {B e K δ : ℝ} {S : Finset ℕ}
variable {w : Laws.Table (r+2) n} {v : Vec (Fin n)}

theorem power_discount (h : Matrices.Data w v) (hn : 4 ≤ n) (hk : (r+2)*k+2=n) :
    Directions.value w v ^ k ≤ Budget.damp (r+2) n (1-Directions.value w v) := by
  apply (Budget.power_bound h.pos.le k).trans
  rw [Budget.damp, exp_le_exp]
  have hd : 4 ≤ r+2 := by have := h.dim; omega
  have hh : n ≤ 2*(r+2)*k := by rw [mul_assoc]; omega
  have hp := sub_nonneg.mpr h.le
  have he := Budget.residual_power hd hp hh
  have hs : 0 ≤ (n:ℝ)*(1-Directions.value w v)/(8*((r+2:ℕ):ℝ)) := by positivity
  linarith only [he,hs]

theorem binomial_bound (hn : 0 < n) (hk : k ≤ n) (d j : ℕ) :
    (k.choose j:ℝ) * ((d.choose 2:ℕ)/(n:ℝ))^j ≤ ((d.choose 2:ℕ):ℝ)^j / j.factorial := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : (k.choose j:ℝ) ≤ (n:ℝ)^j / j.factorial :=
    (Nat.choose_le_pow_div j k).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) _) (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ ((d.choose 2:ℕ)/(n:ℝ))^j)).trans_eq
  rw [div_pow]
  field_simp

theorem lead_real_sum (w : Laws.Table (r+2) n) (k : ℕ) (v : Vec (Fin n)) :
    (∑ j ∈ range (k+1), Rows.lead w v k j) =
      (Directions.value w v * (1 + ((r+2).choose 2:ℝ)/n))^k := by
  rw [mul_pow, add_comm (1:ℝ), add_pow, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Rows.lead, one_pow]
  ring

theorem signal_norm (v : Vec (Fin n)) :
    ‖Diagonal.signal v‖ = Saturation.modulusProduct v * Saturation.purity v := by
  rw [Diagonal.signal, norm_mul, norm_prod, norm_div, Complex.norm_natCast]
  simp only [Complex.norm_conj, Saturation.modulusProduct, Directions.amplitude, Saturation.purity]

end

end SteinerMatchings.Series
