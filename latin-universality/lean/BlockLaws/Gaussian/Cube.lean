module

public import BlockLaws.Gaussian.Statement
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Lebesgue measure on the fundamental cube
-/

@[expose] public section

namespace BlockLaws.Gaussian
open MeasureTheory
noncomputable section

variable {ι : Type} [Fintype ι]

theorem cube_measurable : MeasurableSet (cube ι) := measurableSet_Icc

theorem cube_volume : volume.real (cube ι) = (2 * Real.pi) ^ Fintype.card ι := by
  have hp : (fun _ : ι => -Real.pi) ≤ (fun _ => Real.pi) :=
    fun _ => neg_le_self Real.pi_pos.le
  rw [cube, Measure.real, Real.volume_Icc_pi_toReal hp]
  simp [sub_neg_eq_add, two_mul]

/-- Extending a continuous function by zero outside the cube yields an integrable function. -/
theorem integrable_indicator_cube {E : Type*} [NormedAddCommGroup E]
    {f : (ι → ℝ) → E} (hf : Continuous f) :
    Integrable ((cube ι).indicator f) := by
  rw [integrable_indicator_iff cube_measurable]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

/-- Fubini with the same interval for each coordinate. -/
theorem cube_integral_prod (f : ι → ℝ → ℂ) :
    (∫ x in cube ι, ∏ i, f i (x i)) =
    ∏ i, ∫ t in Set.Icc (-Real.pi) Real.pi, f i t := by
  rw [cube, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) f

end
end BlockLaws.Gaussian
