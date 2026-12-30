module

public import RainbowMatchings.Orders.Data
public import RainbowMatchings.Factors.Basic

@[expose] public section

/-! A finite-difference identity in the index of the product. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open PowerSeries

namespace OrderPoly

def p (r j : ℕ) := coeff r (multiplierSeries j)

def prev : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | r+1 => p r

def A (j : ℕ) : ℝ := 3*(j:ℝ)+2

def B (j : ℕ) : ℝ := (2*(j:ℝ)+1)*((j:ℝ)+1)

theorem initial (j : ℕ) : p 0 j = 1 := by
  simp [p,coeff_zero_eq_constantCoeff_apply,multiplierSeries, map_prod, constantCoeff_inv]

theorem empty (r : ℕ) : p (r+1) 0 = 0 := by
  simp [p,multiplierSeries,coeff_one]

theorem identity (j : ℕ) :
    multiplierSeries (j+1) - multiplierSeries (j+1) * C (A j) * X +
      multiplierSeries (j+1) * X * C (B j) * X = multiplierSeries j - multiplierSeries j * X := by
  let a := 1 - C (2*(j:ℝ)+1) * X
  let b := 1 - C ((j:ℝ)+1) * X
  have ha : a⁻¹ * a = 1 := PowerSeries.inv_mul_cancel _ (by simp [a])
  have hb : b⁻¹ * b = 1 := PowerSeries.inv_mul_cancel _ (by simp [b])
  have hA : C (A j) = C (2*(j:ℝ)+1) + C ((j:ℝ)+1) := by
    rw [← map_add]
    congr 1
    unfold A
    ring
  calc
    _ = multiplierSeries (j+1) * (a * b) := by
      rw [hA, B, map_mul]
      unfold a b
      ring
    _ = multiplierSeries j * (1-X) * (a⁻¹ * a) * (b⁻¹ * b) := by
      rw [multiplierSeries,prod_range_succ]
      change multiplierSeries j * ((1-X)*a⁻¹*b⁻¹) * (a*b) = _
      ac_rfl
    _ = _ := by rw [ha,hb]; ring

theorem shift (r : ℕ) (f : PowerSeries ℝ) : coeff (r+1) (f * X) = coeff r f := by
  simpa only [pow_one] using coeff_mul_X_pow f 1 r

theorem difference (r j : ℕ) : p (r+1) (j+1) - p (r+1) j =
    A j * p r (j+1) - p r j - B j * prev r (j+1) := by
  have h := congrArg (coeff (r+1)) (identity j)
  have he : coeff r (multiplierSeries (j+1) * X) = prev r (j+1) := by
    cases r with
    | zero => simp [prev,coeff_zero_eq_constantCoeff_apply]
    | succ k => exact shift k _
  simp only [map_add,map_sub,shift,coeff_mul_C,he] at h
  unfold p
  linarith

end OrderPoly

end

end RainbowMatchings
