module

public import BlockLaws.Expansion.Packets
public import BlockLaws.Expansion.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Accumulating the corrected errors

Only the sum of the positive second moments is needed, even for an
arbitrary number of letters.
-/

@[expose] public section

namespace BlockLaws.Expansion
open Finset Matrix
noncomputable section

/-- A finite product estimate when the total first-order budget is at most one. -/
theorem product_error {α : Type} [Fintype α] (P : α → ℂ) {u : ℝ} (hu : u ≤ 1)
    (hs : (∑ a, ‖P a - 1‖) ≤ u) : ‖(∏ a, P a) - 1‖ ≤ 2 * u := by
  have he := Finset.norm_prod_one_add_sub_one_le univ (fun a => P a - 1)
  have heq (a : α) : 1 + (P a - 1) = P a := by ring
  simp only [heq] at he
  apply he.trans
  have hp : 0 ≤ u := (sum_nonneg fun _ _ => norm_nonneg _).trans hs
  have ht := Real.abs_exp_sub_one_le ((abs_of_nonneg hp).trans_le hu)
  rw [abs_of_nonneg hp] at ht
  linarith [Real.exp_le_exp.mpr hs, le_abs_self (Real.exp u - 1)]

variable {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
  {F : Fin n → Colour k → ι → ℝ} {M : Matrix ι ι ℝ} {w t : ι → ℝ} {H e : ℝ}

theorem moment_budget (he : 0 ≤ e) (hu : e ≤ 1)
    (hc : ∀ x, |ss r F x - Gaussian.q M x| ≤ e * Gaussian.q M x)
    (hw : Gaussian.q M w ≤ H ^ 2) (ht : Gaussian.q M t ≤ H ^ 2) :
    (∑ z, moment r (packet F w t z)) ≤ 4 * H ^ 2 := by
  have h (x : ι → ℝ) (hx : Gaussian.q M x ≤ H ^ 2) : ss r F x ≤ 2 * H ^ 2 := by
    have ha := (le_abs_self _).trans ((hc x).trans (mul_le_mul_of_nonneg_left hx he))
    linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg H)]
  rw [moment_sum]
  linarith [h w hw, h t ht]

/-- Passing from the individual error 21 e m to the product error 168 e H². -/
theorem corrected_budget (hr : IsLaw r) (hc : centred r F) (he : 0 ≤ e)
    (hu : 2 * e ≤ 1) (hs : 512 * e * H ^ 2 ≤ 1)
    (hm : (∑ z, moment r (packet F w t z)) ≤ 4 * H ^ 2)
    (hw : ∀ z c, |w ⬝ᵥ F z c| ≤ e) (ht : ∀ z c, |t ⬝ᵥ F z c| ≤ e) :
    ‖(∏ z, corrected r (packet F w t z)) - 1‖ ≤ 168 * (e * H ^ 2) := by
  have hp : 0 ≤ e * H ^ 2 := mul_nonneg he (sq_nonneg _)
  have hsum : (∑ z, ‖corrected r (packet F w t z) - 1‖) ≤ 84 * (e * H ^ 2) := by
    calc
      _ ≤ ∑ z, 21 * e * moment r (packet F w t z) :=
        sum_le_sum fun z _ => corrected_error hr (packet_centered hc w t z) he hu
          (packet_norm hw ht z)
      _ ≤ 21 * e * (4 * H ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  exact (product_error _ (by linarith) hsum).trans_eq (by ring)

end
end BlockLaws.Expansion
