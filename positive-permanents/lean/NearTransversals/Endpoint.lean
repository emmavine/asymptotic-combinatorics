module

public import NearTransversals.Paths

@[expose] public section

/-!
# A contour criterion using only the endpoint map

Linear coordinate changes can be inserted on both sides. This allows
estimates in Euclidean spaces while integration uses product coordinates.
-/

namespace NearTransversals.Contour

open Complex MeasureTheory

noncomputable section

variable {ι : Type*} [Fintype ι]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def LinearGrowth (u : E → F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖)

structure SmoothGrowth (u : E → F) : Prop where
  smooth : ContDiff ℝ 2 u
  zero : LinearGrowth u
  first : LinearGrowth (fderiv ℝ u)
  second : LinearGrowth (fderiv ℝ (fderiv ℝ u))

theorem domain_norm_le {x : Domain ι} (hx : x.1 ∈ Set.Icc (0 : ℝ) 1) :
    ‖x‖ ≤ 1 + energy x.2 := by
  rw [Prod.norm_def]
  refine max_le ?_ (norm_le_energy _)
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2.trans (le_add_of_nonneg_right (energy_nonneg _))

variable {u : E → F}

theorem LinearGrowth.slow (h : LinearGrowth u)
    (L : Domain ι →L[ℝ] E) (R : F →L[ℝ] ℂ) :
    Slow (fun x => R (u (L x))) := by
  obtain ⟨C,hC,h⟩ := h
  apply Slow.of_linear_bound (C := ‖R‖ * (C * (1 + ‖L‖))) (by positivity)
  intro x hx
  have he : ‖L x‖ ≤ ‖L‖ * (1 + energy x.2) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (domain_norm_le hx) (norm_nonneg _))
  calc
    _ ≤ ‖R‖ * ‖u (L x)‖ := R.le_opNorm _
    _ ≤ ‖R‖ * (C * (1 + ‖L x‖)) := mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
    _ ≤ ‖R‖ * (C * ((1 + ‖L‖) * (1 + energy x.2))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hC
      linarith [energy_nonneg x.2]
    _ = _ := by ring

theorem derivative_pull (hu : Differentiable ℝ u)
    (L : Domain ι →L[ℝ] E) (R : F →L[ℝ] ℂ) (v : Domain ι) :
    (fun x => fderiv ℝ (fun y => R (u (L y))) x v) =
      fun x => (R.comp (ContinuousLinearMap.apply ℝ F (L v))) (fderiv ℝ u (L x)) := by
  funext x
  have h := R.hasFDerivAt.comp x ((hu (L x)).hasFDerivAt.comp x L.hasFDerivAt)
  exact congrArg (fun A : Domain ι →L[ℝ] ℂ => A v) h.fderiv

theorem tame_pull (h : ContDiff ℝ 1 u) (h₀ : LinearGrowth u)
    (h₁ : LinearGrowth (fderiv ℝ u)) (L : Domain ι →L[ℝ] E) (R : F →L[ℝ] ℂ) :
    Tame (fun x => R (u (L x))) where
  smooth := R.contDiff.comp (h.comp L.contDiff)
  value := h₀.slow _ _
  directions v := by
    rw [derivative_pull (h.differentiable one_ne_zero)]
    exact h₁.slow _ _

theorem SmoothGrowth.tame_pull (hu : SmoothGrowth u)
    (L : Domain ι →L[ℝ] E) (R : F →L[ℝ] ℂ) :
    TameTwo (fun x => R (u (L x))) where
  smooth := R.contDiff.comp (hu.smooth.comp L.contDiff)
  value := hu.zero.slow _ _
  first v := by
    rw [derivative_pull (hu.smooth.differentiable (by norm_num))]
    exact Contour.tame_pull (hu.smooth.fderiv_right (by norm_num)) hu.first hu.second _ _

theorem SmoothGrowth.coordinates (hu : SmoothGrowth u)
    (L : Vec ι →L[ℝ] E) (R : F →L[ℝ] Vec ι) (i : ι) :
    TameTwo (fun x : Domain ι => R (u (L x.2)) i) :=
  hu.tame_pull (L.comp (ContinuousLinearMap.snd ℝ ℝ (Vec ι)))
    ((ContinuousLinearMap.proj i : Vec ι →L[ℝ] ℂ).comp R)

variable [DecidableEq ι]

theorem deformation_of_growth {G P : Vec ι → ℂ} (hG : Poly G) (hP : Poly P)
    (hu : SmoothGrowth u) (L : Vec ι →L[ℝ] E) (R : F →L[ℝ] Vec ι)
    (hc : Coercive (fun z => R (u (L z)))) :
    (∫ z, original G P z) = ∫ z, deformed G P (fun y => R (u (L y))) z :=
  deformation_of_coercive hG hP hc (hu.coordinates L R)

theorem deformed_integrable {G P : Vec ι → ℂ} (hG : Poly G) (hP : Poly P)
    (hu : SmoothGrowth u) (L : Vec ι →L[ℝ] E) (R : F →L[ℝ] Vec ι)
    (hc : Coercive (fun z => R (u (L z)))) :
    Integrable (deformed G P (fun y => R (u (L y)))) := by
  have hw := path_controlled hc (hu.coordinates L R)
  have hi := (hw.integrable hG hP).finish
  rwa [density_slice (hw.smooth.differentiable (by norm_num)) G P
    (path_finish (fun z => R (u (L z))))] at hi

end

end NearTransversals.Contour
