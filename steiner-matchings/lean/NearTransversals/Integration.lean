module

public import NearTransversals.Graph
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Integral invariance under deformation of the graph

Integration by parts in real directions and the fundamental theorem of
calculus suffice. Integrability is required on the time strip, so no
derivative has to be passed through a parameter-dependent integral.
-/

namespace NearTransversals.Contour

open MeasureTheory Function Finset Complex

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev strip (ι : Type*) [Fintype ι] : Measure (Domain ι) :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume

/-- A directional derivative has zero integral if it and the original
function are integrable. -/
theorem integral_direction_zero {f : Vec ι → ℂ} (v : Vec ι)
    (hd : Differentiable ℝ f) (hf : Integrable f)
    (hv : Integrable (fun z => fderiv ℝ f z v)) :
    ∫ z, fderiv ℝ f z v = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Vec ι => (1 : ℂ)) (g := f) (v := v)
    (by simp) (by simpa using hv) (by simpa using hf)
    (fun _ _ => differentiableAt_const _) (fun z _ => hd z)
  simpa using h

/-- A spatial derivative on the strip restricts to the corresponding
directional derivative on each complex slice. -/
theorem sliced_derivative {f : Domain ι → ℂ} (hf : Differentiable ℝ f)
    (t : ℝ) (z v : Vec ι) :
    fderiv ℝ (fun w => f (t,w)) z v = fderiv ℝ f (t,z) (0,v) := by
  have h := (hf (t,z)).hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  exact congrArg (fun L : Vec ι →L[ℝ] ℂ => L v) h.fderiv

theorem strip_direction_zero {f : Domain ι → ℂ} (v : Vec ι)
    (hd : Differentiable ℝ f) (hf : Integrable f (strip ι))
    (hv : Integrable (fun x => fderiv ℝ f x (0,v)) (strip ι)) :
    ∫ x, fderiv ℝ f x (0,v) ∂strip ι = 0 := by
  rw [integral_prod _ hv]
  apply integral_eq_zero_of_ae
  filter_upwards [hf.prod_right_ae, hv.prod_right_ae] with t ht ht'
  have hslice : Differentiable ℝ (fun z => f (t,z)) :=
    hd.comp ((differentiable_const t).prodMk differentiable_id)
  have he : (fun z => fderiv ℝ f (t,z) (0,v)) =
      (fun z => fderiv ℝ (fun w => f (t,w)) z v) :=
    funext fun z => (sliced_derivative hd t z v).symm
  rw [he] at ht' ⊢
  exact integral_direction_zero v hslice ht ht'

theorem integral_time_derivative {f : Domain ι → ℂ} (hd : Differentiable ℝ f)
    (h₀ : Integrable (fun z => f (0,z))) (h₁ : Integrable (fun z => f (1,z)))
    (ht : Integrable (fun x => fderiv ℝ f x (1,0)) (strip ι)) :
    (∫ x, fderiv ℝ f x (1,0) ∂strip ι) = (∫ z, f (1,z)) - ∫ z, f (0,z) := by
  rw [integral_prod_symm _ ht, ← integral_sub h₁ h₀]
  apply integral_congr_ae
  filter_upwards [ht.prod_left_ae] with z hz
  have hder (t : ℝ) : HasDerivAt (fun s => f (s,z)) (fderiv ℝ f (t,z) (1,0)) t :=
    (hd (t,z)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
  have hi : IntervalIntegrable (fun t => fderiv ℝ f (t,z) (1,0)) volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hz
  exact (intervalIntegral.integral_of_le zero_le_one).symm.trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hi)

variable {H : Vec ι × Vec ι → ℂ} {W : Domain ι → Vec ι}

/-- The exact integrability conditions used by the deformation. -/
structure IntegrableGraph (H : Vec ι × Vec ι → ℂ) (W : Domain ι → Vec ι) : Prop where
  start : Integrable (fun z => density H W (0,z))
  finish : Integrable (fun z => density H W (1,z))
  fields : ∀ i, Integrable (flux H W i) (strip ι)
  realPart : ∀ i, Integrable (fun x => fderiv ℝ (flux H W i) x (spatial i).1) (strip ι)
  imagPart : ∀ i, Integrable (fun x => fderiv ℝ (flux H W i) x (spatial i).2) (strip ι)

theorem integral_flux_zero (hH : Differentiable ℂ H) (hw : ContDiff ℝ 2 W)
    (hi : IntegrableGraph H W) (i : ι) :
    ∫ x, along (spatial i) (flux H W i) x ∂strip ι = 0 := by
  have hr := strip_direction_zero (Pi.single i (1/2)) (flux_diff hH hw i)
    (hi.fields i) (hi.realPart i)
  have hc := strip_direction_zero (Pi.single i (I/2)) (flux_diff hH hw i)
    (hi.fields i) (hi.imagPart i)
  unfold along
  have hi' : Integrable (fun x => I • (fderiv ℝ (flux H W i) x (spatial i).2)) (strip ι) :=
    (hi.imagPart i).smul I
  rw [integral_add (hi.realPart i) hi', integral_smul]
  simp only [spatial, hr, hc, smul_zero, add_zero]

/-- Equality of the two graph integrals. -/
theorem integral_invariant (hH : Differentiable ℂ H) (hw : ContDiff ℝ 2 W)
    (hi : IntegrableGraph H W) :
    (∫ z, density H W (1,z)) = ∫ z, density H W (0,z) := by
  have hf (i : ι) (_ : i ∈ (univ : Finset ι)) :
      Integrable (along (spatial i) (flux H W i)) (strip ι) :=
    (hi.realPart i).add ((hi.imagPart i).smul I)
  have ht : Integrable (fun x => fderiv ℝ (density H W) x (1,0)) (strip ι) := by
    simp_rw [density_divergence hH hw]
    exact integrable_finsetSum _ hf
  apply sub_eq_zero.mp
  rw [← integral_time_derivative (density_diff hH hw) hi.start hi.finish ht]
  simp_rw [density_divergence hH hw]
  rw [integral_finsetSum _ hf]
  exact sum_eq_zero fun i _ => integral_flux_zero hH hw hi i

end

end NearTransversals.Contour
