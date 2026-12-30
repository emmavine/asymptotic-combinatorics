module

public import NearTransversals.Polynomials

@[expose] public section

/-!
# Gaussian contour deformation for polynomials

The assumptions below refer only to the graph, independently of both
polynomials. Integrability of the individual fluxes is proved here.
-/

namespace NearTransversals.Contour

open Complex Finset Function MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Smoothness and growth of the graph and coercivity of its phase. -/
structure Controlled (W : Domain ι → Vec ι) : Prop where
  smooth : ContDiff ℝ 2 W
  value : ∀ i, Tame (fun x => W x i)
  first : ∀ v i, Tame (fun x => fderiv ℝ W x v i)
  decay : Decays (phase W)

variable {W : Domain ι → Vec ι} {G P : Vec ι → ℂ}

theorem Controlled.jac_tame (hW : Controlled W) (p : ι → Domain ι × Domain ι) :
    Tame (jac p W) := by
  apply Tame.det
  intro i j
  change Tame (fun x => fderiv ℝ W x (p i).1 j + I * fderiv ℝ W x (p i).2 j)
  exact (hW.first _ j).add ((Tame.const I).mul (hW.first _ j))

def amplitude (p : ι → Domain ι × Domain ι) (G P : Vec ι → ℂ) (W : Domain ι → Vec ι)
    (x : Domain ι) : ℂ :=
  G x.2 * reflected P (W x) * jac p W x

theorem Controlled.amplitude_tame (hW : Controlled W) (hG : Poly G) (hP : Poly P)
    (p : ι → Domain ι × Domain ι) : Tame (amplitude p G P W) :=
  (hG.base_tame.mul (hP.reflected.comp_tame hW.value)).mul (hW.jac_tame p)

theorem density_factor (G P : Vec ι → ℂ) (W : Domain ι → Vec ι) :
    density (kernel G P) W = fun x => amplitude spatial G P W x * exp (phase W x) := by
  funext x
  exact mul_right_comm _ _ _

theorem flux_factor (G P : Vec ι → ℂ) (W : Domain ι → Vec ι) (i : ι) :
    flux (kernel G P) W i =
      fun x => amplitude (update spatial i time) G P W x * exp (phase W x) := by
  funext x
  exact mul_right_comm _ _ _

theorem Controlled.integrable (hW : Controlled W) (hG : Poly G) (hP : Poly P) :
    IntegrableGraph (kernel G P) W where
  start := by
    rw [density_factor]
    exact (hW.amplitude_tame hG hP spatial).gaussian_slice (phase_tame hW.value)
      hW.decay ⟨le_rfl, zero_le_one⟩
  finish := by
    rw [density_factor]
    exact (hW.amplitude_tame hG hP spatial).gaussian_slice (phase_tame hW.value)
      hW.decay ⟨zero_le_one, le_rfl⟩
  fields i := by
    rw [flux_factor]
    exact (hW.amplitude_tame hG hP _).gaussian_strip (phase_tame hW.value) hW.decay
  realPart i := by
    rw [flux_factor]
    exact (hW.amplitude_tame hG hP _).gaussian_deriv (phase_tame hW.value) hW.decay _
  imagPart i := by
    rw [flux_factor]
    exact (hW.amplitude_tame hG hP _).gaussian_deriv (phase_tame hW.value) hW.decay _

/-- The spatial columns depend only on the slice at t. -/
theorem derivative_slice {t : ℝ} (hW : Differentiable ℝ W) (z v : Vec ι) :
    fderiv ℝ (fun w => W (t,w)) z v = fderiv ℝ W (t,z) (0,v) := by
  have h := (hW (t,z)).hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  exact congrArg (fun L : Vec ι →L[ℝ] Vec ι => L v) h.fderiv

theorem bar_derivative (z v : Vec ι) :
    fderiv ℝ bar z v = bar v := by
  let L : Vec ι →L[ℝ] Vec ι := ContinuousLinearMap.pi fun i =>
    (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
  change fderiv ℝ L z v = L v
  rw [L.fderiv]

/-- Antiholomorphic Jacobian in ordinary coordinates, indexed by columns. -/
def barJac (w : Vec ι → Vec ι) (z : Vec ι) : ℂ :=
  detMap (fun i => along (Pi.single i (1/2), Pi.single i (I/2)) w z)

theorem jac_slice (hW : Differentiable ℝ W) (t : ℝ) (z : Vec ι) :
    jac spatial W (t,z) = barJac (fun w => W (t,w)) z := by
  unfold jac barJac columns spatial along
  simp only [derivative_slice hW]

theorem barJac_bar (z : Vec ι) : barJac bar z = 1 := by
  have h : (fun i => along (Pi.single i (1/2), Pi.single i (I/2)) bar z) =
      fun i => Pi.single i (1 : ℂ) := by
    funext i j
    by_cases hj : j = i
    · subst j
      have hc : conj (2 : ℂ) = 2 := by
        rw [← one_add_one_eq_two, map_add, map_one]
      simp [along, bar_derivative, bar, ← mul_div_assoc, hc]
      ring
    · simp [along, bar_derivative, bar, Pi.single_apply, hj]
  rw [barJac, h, detMap_apply]
  have hid : Matrix.of (fun i : ι => Pi.single i (1 : ℂ)) = 1 := by
    ext i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [hid, Matrix.det_one]

/-- Unnormalised complex Gaussian pairing. -/
def original (G P : Vec ι → ℂ) (z : Vec ι) : ℂ :=
  G z * conj (P z) * exp (-(∑ i, z i * conj (z i)))

/-- The deformed integrand uses w, whereas the graph takes the value bar w. -/
def deformed (G P : Vec ι → ℂ) (w : Vec ι → Vec ι) (z : Vec ι) : ℂ :=
  G z * conj (P (w z)) * exp (-(∑ i, z i * conj (w z i))) * barJac (bar ∘ w) z

theorem density_slice (hW : Differentiable ℝ W) (G P : Vec ι → ℂ)
    {t : ℝ} {w : Vec ι → Vec ι} (hw : ∀ z, W (t,z) = bar (w z)) :
    (fun z => density (kernel G P) W (t,z)) = deformed G P w := by
  funext z
  have he : (fun s => W (t,s)) = bar ∘ w := funext hw
  rw [density, jac_slice hW, he, onGraph, hw]
  simp only [kernel, reflected, bar_bar, deformed]
  rfl

theorem density_initial (hW : Differentiable ℝ W) (G P : Vec ι → ℂ)
    (h₀ : ∀ z, W (0,z) = bar z) :
    (fun z => density (kernel G P) W (0,z)) = original G P := by
  rw [density_slice hW G P (w := id) h₀]
  funext z
  simp [deformed, Function.comp_id, barJac_bar, original]

/-- The Gaussian deformation identity for a graph satisfying the stated
smoothness, growth and coercivity bounds. -/
theorem gaussian_deformation (hG : Poly G) (hP : Poly P)
    (hW : Controlled W) (h₀ : ∀ z, W (0,z) = bar z)
    {w : Vec ι → Vec ι} (h₁ : ∀ z, W (1,z) = bar (w z)) :
    (∫ z, original G P z) = ∫ z, deformed G P w z := by
  have hd := hW.smooth.differentiable (by norm_num)
  rw [← density_initial hd G P h₀, ← density_slice hd G P h₁]
  exact (integral_invariant (kernel_diff hG hP) hW.smooth (hW.integrable hG hP)).symm

end

end NearTransversals.Contour
