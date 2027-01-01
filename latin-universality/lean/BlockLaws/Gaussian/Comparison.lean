module

public import BlockLaws.Gaussian.Cube
public import BlockLaws.Gaussian.Mass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Comparing a cube integral with the Gaussian mass

A pointwise estimate for the zero extension avoids any boundary argument for
the ellipsoid. The extra wider Gaussian controls the entire omitted tail.
-/

@[expose] public section

namespace BlockLaws.Gaussian
open Matrix MeasureTheory
noncomputable section

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}
  {f : (ι → ℝ) → ℂ} {α β H : ℝ}

/-- The main kernel and the wider kernel are both defined on the whole space. -/
theorem pointwise_error (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hc : {t | q A t ≤ H ^ 2} ⊆ cube ι)
    (hi : ∀ t, q A t ≤ H ^ 2 →
      ‖f t - (Real.exp (-q A t / 2) : ℂ)‖ ≤ α * Real.exp (-q A t / 2))
    (ho : ∀ t ∈ cube ι, H ^ 2 < q A t → ‖f t‖ ≤ β) (t : ι → ℝ) :
    ‖(cube ι).indicator f t - (Real.exp (-q A t / 2) : ℂ)‖ ≤
      α * Real.exp (-q A t / 2) + Real.exp (-(H ^ 2) / 4) * Real.exp (-q A t / 4) +
      (cube ι).indicator (fun _ => β) t := by
  by_cases ht : q A t ≤ H ^ 2
  · rw [Set.indicator_of_mem (hc ht), Set.indicator_of_mem (hc ht)]
    exact (hi t ht).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right hβ))
  · have hq := lt_of_not_ge ht
    have hg : Real.exp (-q A t / 2) ≤ Real.exp (-(H ^ 2) / 4) * Real.exp (-q A t / 4) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    have hb : ‖(cube ι).indicator f t‖ ≤ (cube ι).indicator (fun _ => β) t := by
      by_cases hm : t ∈ cube ι
      · simpa only [Set.indicator_of_mem hm] using ho t hm hq
      · simp [Set.indicator_of_notMem hm]
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    linarith [mul_nonneg hα (Real.exp_pos (-q A t / 2)).le]

variable [DecidableEq ι]

/-- Integrating the three terms gives the desired approximation. -/
theorem cubeEstimate_of_kernelData (hk : KernelData A) : CubeEstimate A := by
  intro f hf α β H hα hβ _ hc hi ho
  have hf' := integrable_indicator_cube hf
  have hg : Integrable (fun t => (Real.exp (-q A t / 2) : ℂ)) := hk.integrable.ofReal
  have hb : Integrable ((cube ι).indicator (fun _ => β)) :=
    integrable_indicator_cube continuous_const
  have hu := hk.integrable.const_mul α
  have hw := hk.wider.const_mul (Real.exp (-(H ^ 2) / 4))
  have h := norm_integral_le_of_norm_le ((hu.add hw).add hb)
    (Filter.Eventually.of_forall (pointwise_error hα hβ hc hi ho))
  rw [integral_sub hf' hg, integral_indicator cube_measurable, integral_complex_ofReal, hk.main,
    integral_add' (hu.add hw) hb, integral_add' hu hw, integral_const_mul, integral_const_mul,
    hk.main, integral_indicator cube_measurable, setIntegral_const, cube_volume, smul_eq_mul] at h
  apply h.trans
  calc
    _ ≤ α * normal A + Real.exp (-(H ^ 2) / 4) * ((2 : ℝ) ^ Fintype.card ι * normal A) +
        (2 * Real.pi) ^ Fintype.card ι * β :=
      add_le_add_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hk.mass_le (Real.exp_pos _).le) _) _
    _ = _ := by ring

/-- A relative estimate on an inner ellipsoid and a uniform bound elsewhere in
the cube suffice for an explicit bound on the integral. -/
theorem cube_error (hA : A.PosDef) (hf : Continuous f) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hH : 0 ≤ H) (hc : {t | q A t ≤ H ^ 2} ⊆ cube ι)
    (hi : ∀ t, q A t ≤ H ^ 2 →
      ‖f t - (Real.exp (-q A t / 2) : ℂ)‖ ≤ α * Real.exp (-q A t / 2))
    (ho : ∀ t ∈ cube ι, H ^ 2 < q A t → ‖f t‖ ≤ β) :
    ‖(∫ t in cube ι, f t) - (normal A : ℂ)‖ ≤
      (α + (2 : ℝ) ^ Fintype.card ι * Real.exp (-(H ^ 2) / 4)) * normal A +
      β * (2 * Real.pi) ^ Fintype.card ι :=
  cubeEstimate_of_kernelData (kernelData hA) hf hα hβ hH hc hi ho

end
end BlockLaws.Gaussian
