module

public import NearTransversals.Cofactors
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complex combinations of real directional derivatives

A pair (a,b) acts as D_a + i D_b. These pairs can represent both the
time derivative and each antiholomorphic derivative on the spatial variables.
-/

namespace NearTransversals.Contour

open Complex Function Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def along (p : E × E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x p.1 + I • fderiv ℝ f x p.2

@[simp] theorem along_real (p : E) (f : E → F) (x : E) :
    along (p, 0) f x = fderiv ℝ f x p := by simp [along]

theorem along_mul (p : E × E) {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along p (fun y => f y * g y) x = along p f x * g x + f x * along p g x := by
  simp only [along, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem along_pi {f : ι → E → F} (p : E × E) {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    along p (fun y i => f i y) x = fun i => along p (f i) x := by
  unfold along
  rw [fderiv_pi hf]
  rfl

section ComplexSpace

variable [IsScalarTower ℝ ℂ F]

def evalPair (p : E × E) : (E →L[ℝ] F) →L[ℝ] F :=
  ContinuousLinearMap.apply ℝ F p.1 + I • ContinuousLinearMap.apply ℝ F p.2

theorem along_contDiff (p : E × E) {f : E → F} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (along p f) :=
  (evalPair (F := F) p).contDiff.comp (hf.fderiv_right (by norm_num))

theorem along_diff (p : E × E) {f : E → F} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (along p f) := (along_contDiff p hf).differentiable one_ne_zero

theorem along_fderiv (p : E × E) {f : E → F} (hf : ContDiff ℝ 2 f) (x v : E) :
    fderiv ℝ (along p f) x v =
      fderiv ℝ (fderiv ℝ f) x v p.1 + I • fderiv ℝ (fderiv ℝ f) x v p.2 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h := (evalPair (F := F) p).hasFDerivAt.comp x hd.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] F => L v) h.fderiv

/-- Symmetry of the mixed derivatives, using the real C² theorem. -/
theorem along_comm (p q : E × E) {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) :
    along p (along q f) x = along q (along p f) x := by
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  change fderiv ℝ (along q f) x p.1 + I • fderiv ℝ (along q f) x p.2 =
    fderiv ℝ (along p f) x q.1 + I • fderiv ℝ (along p f) x q.2
  rw [along_fderiv q hf, along_fderiv q hf, along_fderiv p hf, along_fderiv p hf,
    hs p.1 q.1, hs p.1 q.2, hs p.2 q.1, hs p.2 q.2, smul_add, smul_add]
  ac_rfl

/-- Composition with a complex differentiable scalar function. -/
theorem along_holomorphic (p : E × E) {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) {g : F → ℂ} {L : F →L[ℂ] ℂ}
    (hg : HasFDerivAt g L (f x)) :
    along p (fun y => g (f y)) x = L (along p f x) := by
  have h := (hg.restrictScalars ℝ).comp x hf.hasFDerivAt
  unfold along
  change fderiv ℝ (g ∘ f) x p.1 + I • fderiv ℝ (g ∘ f) x p.2 = _
  rw [h.fderiv, map_add, map_smul]
  rfl

end ComplexSpace

/-- The derivative of the determinant as a sum over columns. -/
theorem along_det (p : E × E) {f : ι → E → Vec ι} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    along p (fun y => detMap (fun i => f i y)) x =
      ∑ i, detMap (update (fun j => f j x) i (along p (f i) x)) := by
  rw [along_holomorphic p (differentiableAt_pi.mpr hf) (detMap.hasFDerivAt _),
    along_pi p hf, ContinuousMultilinearMap.linearDeriv_apply]

theorem det_diff {f : ι → E → Vec ι} {x : E} (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => detMap (fun i => f i y)) x :=
  (((detMap (ι := ι)).hasFDerivAt (fun i => f i x)).restrictScalars ℝ).differentiableAt.comp x
    (show DifferentiableAt ℝ (fun y i => f i y) x from differentiableAt_pi.mpr hf)

end

end NearTransversals.Contour
