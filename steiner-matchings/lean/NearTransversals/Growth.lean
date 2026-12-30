module

public import NearTransversals.Gaussian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! First-order growth bounds and integrability of Gaussian derivatives. -/

namespace NearTransversals.Contour

open Complex Finset MeasureTheory Function

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A C¹ coefficient and each of its fixed directional derivatives
are dominated by every growing Gaussian on the closed strip. -/
structure Tame (f : Domain ι → ℂ) : Prop where
  smooth : ContDiff ℝ 1 f
  value : Slow f
  directions : ∀ v, Slow (fun x => fderiv ℝ f x v)

variable {f g : Domain ι → ℂ}

theorem Tame.diff (h : Tame f) : Differentiable ℝ f :=
  h.smooth.differentiable one_ne_zero

theorem Tame.const (c : ℂ) : Tame (fun _ : Domain ι => c) where
  smooth := contDiff_const
  value := Slow.const _
  directions v := by
    simp only [fderiv_fun_const, ContinuousLinearMap.zero_apply]
    exact Slow.const _

theorem Tame.coord (i : ι) : Tame (fun x : Domain ι => x.2 i) where
  smooth := (contDiff_apply ℝ (fun _ : ι => ℂ) i).comp contDiff_snd
  value := Slow.coord _
  directions v := by
    let L : Domain ι →L[ℝ] ℂ := (ContinuousLinearMap.proj i : Vec ι →L[ℝ] ℂ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Vec ι))
    change Slow (fun x => fderiv ℝ L x v)
    simp only [L.fderiv]
    exact Slow.const _

theorem Tame.add (hf : Tame f) (hg : Tame g) : Tame (fun x => f x + g x) where
  smooth := hf.smooth.add hg.smooth
  value := hf.value.add hg.value
  directions v := by
    simp_rw [fderiv_fun_add (hf.diff _) (hg.diff _), ContinuousLinearMap.add_apply]
    exact (hf.directions v).add (hg.directions v)

theorem Tame.neg (hf : Tame f) : Tame (fun x => -f x) where
  smooth := hf.smooth.neg
  value := hf.value.neg
  directions v := by
    simp_rw [fderiv_fun_neg, ContinuousLinearMap.neg_apply]
    exact (hf.directions v).neg

theorem Tame.sub (hf : Tame f) (hg : Tame g) : Tame (fun x => f x - g x) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Tame.mul (hf : Tame f) (hg : Tame g) : Tame (fun x => f x * g x) where
  smooth := hf.smooth.mul hg.smooth
  value := hf.value.mul hg.value
  directions v := by
    simp_rw [fderiv_fun_mul (hf.diff _) (hg.diff _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact (hf.value.mul (hg.directions v)).add (hg.value.mul (hf.directions v))

theorem Tame.pow (hf : Tame f) (n : ℕ) : Tame (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Tame.const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem Tame.sum {κ : Type*} (s : Finset κ) {f : κ → Domain ι → ℂ}
    (h : ∀ i ∈ s, Tame (f i)) : Tame (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Tame.const (ι := ι) 0)
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Tame.prod {κ : Type*} (s : Finset κ) {f : κ → Domain ι → ℂ}
    (h : ∀ i ∈ s, Tame (f i)) : Tame (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Tame.const (ι := ι) 1)
  | @insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Tame.gaussian_strip (hf : Tame f) (hg : Tame g) (hd : Decays g) :
    Integrable (fun x => f x * exp (g x)) (strip ι) :=
  hf.value.integrable_strip hd (hf.smooth.mul hg.smooth.cexp).continuous

theorem Tame.gaussian_slice (hf : Tame f) (hg : Tame g) (hd : Decays g)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun z => f (t,z) * exp (g (t,z))) :=
  hf.value.integrable_slice hd (hf.smooth.mul hg.smooth.cexp).continuous ht

theorem Tame.gaussian_deriv (hf : Tame f) (hg : Tame g) (hd : Decays g) (v : Domain ι) :
    Integrable (fun x => fderiv ℝ (fun y => f y * exp (g y)) x v) (strip ι) := by
  let k := fun x => fderiv ℝ f x v + f x * fderiv ℝ g x v
  have hk : Slow k := (hf.directions v).add (hf.value.mul (hg.directions v))
  have he : (fun x => fderiv ℝ (fun y => f y * exp (g y)) x v) =
      fun x => k x * exp (g x) := by
    funext x
    rw [fderiv_fun_mul (hf.diff x) (hg.diff x).cexp, (hg.diff x).hasFDerivAt.cexp.fderiv]
    simp only [k, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [he]
  refine hk.integrable_strip hd ?_
  rw [← he]
  exact ((hf.smooth.mul hg.smooth.cexp).continuous_fderiv one_ne_zero).clm_apply
    continuous_const

variable [DecidableEq ι]

theorem Tame.det {A : Domain ι → Columns ι}
    (h : ∀ i j, Tame (fun x => A x i j)) :
    Tame (fun x => detMap (A x)) := by
  simp_rw [detMap_apply, Matrix.det_apply', Matrix.of_apply]
  apply Tame.sum
  intro σ _
  exact (Tame.const _).mul (Tame.prod _ fun j _ => h (σ j) j)

end

end NearTransversals.Contour
