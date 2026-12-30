module

public import NearTransversals.Deformation

@[expose] public section

/-! Reduction from a controlled graph to a straight-line interpolation. -/

namespace NearTransversals.Contour

open Complex Function Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι]

structure TameTwo (f : Domain ι → ℂ) : Prop where
  smooth : ContDiff ℝ 2 f
  value : Slow f
  first : ∀ v, Tame (fun x => fderiv ℝ f x v)

variable {f g : Domain ι → ℂ}

theorem TameTwo.tame (hf : TameTwo f) : Tame f where
  smooth := hf.smooth.of_le (by norm_num)
  value := hf.value
  directions v := (hf.first v).value

theorem TameTwo.add (hf : TameTwo f) (hg : TameTwo g) :
    TameTwo (fun x => f x + g x) where
  smooth := hf.smooth.add hg.smooth
  value := hf.value.add hg.value
  first v := by
    simp_rw [fderiv_fun_add (hf.tame.diff _) (hg.tame.diff _), ContinuousLinearMap.add_apply]
    exact (hf.first v).add (hg.first v)

theorem TameTwo.sub (hf : TameTwo f) (hg : TameTwo g) :
    TameTwo (fun x => f x - g x) where
  smooth := hf.smooth.sub hg.smooth
  value := (hf.tame.sub hg.tame).value
  first v := by
    simp_rw [fderiv_fun_sub (hf.tame.diff _) (hg.tame.diff _), ContinuousLinearMap.sub_apply]
    exact (hf.first v).sub (hg.first v)

theorem TameTwo.mul (hf : TameTwo f) (hg : TameTwo g) :
    TameTwo (fun x => f x * g x) where
  smooth := hf.smooth.mul hg.smooth
  value := hf.value.mul hg.value
  first v := by
    simp_rw [fderiv_fun_mul (hf.tame.diff _) (hg.tame.diff _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact (hf.tame.mul (hg.first v)).add (hg.tame.mul (hf.first v))

theorem Slow.conjugate (hf : Slow f) : Slow (fun x => conj (f x)) := by
  unfold Slow
  simp only [Complex.norm_conj]
  exact hf

theorem conjugate_deriv (hf : Differentiable ℝ f) (x v : Domain ι) :
    fderiv ℝ (fun y => conj (f y)) x v = conj (fderiv ℝ f x v) := by
  have hh := conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hf x).hasFDerivAt
  exact congrArg (fun L : Domain ι →L[ℝ] ℂ => L v) hh.fderiv

theorem Tame.conjugate (hf : Tame f) : Tame (fun x => conj (f x)) where
  smooth := conjCLE.toContinuousLinearMap.contDiff.comp hf.smooth
  value := hf.value.conjugate
  directions v := by
    simp_rw [conjugate_deriv hf.diff]
    exact (hf.directions v).conjugate

theorem TameTwo.conjugate (hf : TameTwo f) : TameTwo (fun x => conj (f x)) where
  smooth := conjCLE.toContinuousLinearMap.contDiff.comp hf.smooth
  value := hf.value.conjugate
  first v := by
    simp_rw [conjugate_deriv hf.tame.diff]
    exact (hf.first v).conjugate

theorem TameTwo.linear (L : Domain ι →L[ℝ] ℂ) (hs : Slow L) : TameTwo L where
  smooth := L.contDiff
  value := hs
  first v := by
    simp only [L.fderiv]
    exact Tame.const _

theorem TameTwo.coord (i : ι) : TameTwo (fun x : Domain ι => x.2 i) :=
  .linear ((ContinuousLinearMap.proj i : Vec ι →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (Vec ι)))
    (Slow.coord i)

theorem TameTwo.clock : TameTwo (fun x : Domain ι => (x.1 : ℂ)) := by
  apply TameTwo.linear (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (Vec ι)))
  apply Slow.of_bound (C := 1) zero_le_one
  intro x hx
  change ‖(x.1 : ℂ)‖ ≤ 1
  simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

/-- Linear interpolation between the undeformed and deformed graphs. -/
def path (w : Vec ι → Vec ι) (x : Domain ι) : Vec ι :=
  fun i => conj (x.2 i) + (x.1 : ℂ) * (conj (w x.2 i) - conj (x.2 i))

theorem path_start (w : Vec ι → Vec ι) (z : Vec ι) :
    path w (0,z) = bar z := by funext i; simp [path,bar]

theorem path_finish (w : Vec ι → Vec ι) (z : Vec ι) :
    path w (1,z) = bar (w z) := by funext i; simp [path,bar]

/-- Pointwise lower bound on the real part of z · bar(w). -/
def Coercive (w : Vec ι → Vec ι) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ z, a * energy z ≤ (∑ i, z i * conj (w z i)).re

theorem square_sum (z : Vec ι) :
    (∑ i, z i * conj (z i)) = (energy z : ℂ) := by
  simp [energy, Complex.mul_conj', Complex.ofReal_sum]

variable {w : Vec ι → Vec ι}

theorem Coercive.decay (hc : Coercive w) : Decays (phase (path w)) := by
  obtain ⟨a,ha,ha',h⟩ := hc
  refine ⟨a, ha, fun x hx => ?_⟩
  have he : ∑ i, x.2 i * path w x i = (energy x.2 : ℂ) +
      (x.1 : ℂ) * ((∑ i, x.2 i * conj (w x.2 i)) - (energy x.2 : ℂ)) := by
    rw [← square_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold path
    ring
  rw [phase, he, neg_re, add_re, ofReal_re, re_ofReal_mul, sub_re, ofReal_re, neg_mul,
    neg_le_neg_iff]
  have h₀ := mul_nonneg (sub_nonneg.mpr hx.2)
    (sub_nonneg.mpr (mul_le_of_le_one_left (energy_nonneg x.2) ha'))
  linarith [mul_le_mul_of_nonneg_left (h x.2) hx.1]

theorem path_coords (hw : ∀ i, TameTwo (fun x : Domain ι => w x.2 i)) (i : ι) :
    TameTwo (fun x => path w x i) :=
  (TameTwo.coord i).conjugate.add
    (TameTwo.clock.mul ((hw i).conjugate.sub (TameTwo.coord i).conjugate))

variable [DecidableEq ι]

theorem path_controlled (hc : Coercive w)
    (hw : ∀ i, TameTwo (fun x : Domain ι => w x.2 i)) : Controlled (path w) := by
  have h : ContDiff ℝ 2 (path w) := contDiff_pi.mpr fun i => (path_coords hw i).smooth
  refine ⟨h, fun i => (path_coords hw i).tame, ?_, hc.decay⟩
  intro v i
  have ht := (path_coords hw i).first v
  have he (x : Domain ι) : fderiv ℝ (fun y => path w y i) x v =
      fderiv ℝ (path w) x v i := by
    rw [fderiv_apply (h.differentiable (by norm_num) x)]
    rfl
  simp_rw [he] at ht
  exact ht

theorem deformation_of_coercive {G P : Vec ι → ℂ} (hG : Poly G) (hP : Poly P)
    (hc : Coercive w) (hw : ∀ i, TameTwo (fun x : Domain ι => w x.2 i)) :
    (∫ z, original G P z) = ∫ z, deformed G P w z :=
  gaussian_deformation hG hP (path_controlled hc hw) (path_start w) (path_finish w)

theorem original_integrable {G P : Vec ι → ℂ} (hG : Poly G) (hP : Poly P) :
    Integrable (original G P) := by
  have hc : Coercive (id : Vec ι → Vec ι) := by
    refine ⟨1, zero_lt_one, le_rfl, fun z => ?_⟩
    simp [square_sum]
  have hw := path_controlled hc TameTwo.coord
  have hi := (hw.integrable hG hP).start
  rwa [density_initial (hw.smooth.differentiable (by norm_num)) G P (path_start id)] at hi

end

end NearTransversals.Contour
