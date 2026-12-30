module

public import SteinerMatchings.Series
public import SteinerMatchings.Series.Cutoff
public import SteinerMatchings.Series.Coefficients

@[expose] public section

/-! The uniform summation criterion and the charge from the leading terms. -/

namespace SteinerMatchings.Series

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Directions Rows
open Real

variable {r n k j : ℕ} {w : Laws.Table (r+2) n} {v : Vec (Fin n)}

/-- The order cutoff, damping threshold and tolerance are independent of the last index. -/
theorem convergence : Convergence := convergence_of selection

/-- A summable majorant for the coefficients of the diagonal contribution. -/
theorem lead_bound (h : Matrices.Data w v) (hn : 4 ≤ n) (hk : (r+2)*k+2=n) (j : ℕ) :
    Rows.lead w v k j ≤ ((((r+2).choose 2:ℕ):ℝ)^j / j.factorial) *
      Budget.damp (r+2) n (1-Directions.value w v) := by
  have hh : k ≤ n := (Nat.le_mul_of_pos_left k (by omega : 0 < r+2)).trans (by omega)
  rw [Rows.lead, mul_right_comm]
  exact mul_le_mul (binomial_bound h.order hh _ _) (power_discount h hn hk)
    (pow_nonneg h.pos.le _) (by positivity)

/-- Both factors of the signed phase have modulus at most one. -/
theorem signal_bound (h : Matrices.Data w v) : ‖Diagonal.signal v‖ ≤ 1 := by
  rw [signal_norm]
  exact (mul_le_of_le_one_right (Saturation.modulus_nonneg v)
    (Saturation.purity_le h.order v)).trans (Saturation.modulus_le h.unit)

/-- No stationarity or positivity hypotheses enter the finite binomial sum. -/
theorem lead_sum (w : Laws.Table (r+2) n) (k : ℕ) (v : Vec (Fin n)) :
    (∑ j ∈ range (k+1), (Rows.lead w v k j : ℂ) * Diagonal.signal v) =
      Directions.charge w k v := by
  rw [← sum_mul, ← Complex.ofReal_sum, lead_real_sum, Complex.ofReal_pow,
    Directions.charge, Diagonal.signal, mul_assoc]

end

end SteinerMatchings.Series
