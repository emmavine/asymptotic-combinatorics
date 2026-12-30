module

public import NearTransversals.Divergence
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

@[expose] public section

/-! The complex graph with time adjoined as a real coordinate. -/

namespace NearTransversals.Contour

open Complex Function Finset
open scoped ComplexConjugate

noncomputable section

abbrev Domain (ι : Type*) := ℝ × Vec ι

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def time : Domain ι × Domain ι := ((1,0),0)

/-- The factors 1/2 give ∂̄ z̄ = 1. -/
def spatial (i : ι) : Domain ι × Domain ι :=
  ((0, Pi.single i (1/2)), (0, Pi.single i (I/2)))

theorem along_time_base (x : Domain ι) :
    along time Prod.snd x = (0 : Vec ι) := by
  simp [time, along, fderiv_snd]

theorem along_spatial_base (x : Domain ι) (i : ι) :
    along (spatial i) Prod.snd x = (0 : Vec ι) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [spatial, along, fderiv_snd, ← mul_div_assoc]
    ring
  · simp [spatial, along, fderiv_snd, Pi.single_apply, h]

def onGraph (H : Vec ι × Vec ι → ℂ) (W : Domain ι → Vec ι) (x : Domain ι) : ℂ :=
  H (x.2, W x)

theorem graph_diff {H : Vec ι × Vec ι → ℂ} {W : Domain ι → Vec ι}
    (hH : Differentiable ℂ H) (hw : ContDiff ℝ 2 W) :
    Differentiable ℝ (onGraph H W) :=
  (hH.restrictScalars ℝ).comp
    (differentiable_snd.prodMk (hw.differentiable (by norm_num)))

theorem along_graph {H : Vec ι × Vec ι → ℂ} {W : Domain ι → Vec ι}
    (hH : Differentiable ℂ H) (hw : ContDiff ℝ 2 W)
    (x : Domain ι) (p : Domain ι × Domain ι) (hp : along p Prod.snd x = (0 : Vec ι)) :
    along p (onGraph H W) x = fderiv ℂ H (x.2, W x) (0, along p W x) := by
  have hw' := hw.differentiable (by norm_num) x
  have hi : DifferentiableAt ℝ (@Prod.snd ℝ (Vec ι)) x := differentiableAt_snd
  have he : along p (fun y => (y.2, W y)) x = (0, along p W x) := by
    unfold along
    rw [hi.fderiv_prodMk hw']
    exact Prod.ext hp rfl
  exact (along_holomorphic p (hi.prodMk hw') (hH (x.2, W x)).hasFDerivAt).trans
    (congrArg (fderiv ℂ H (x.2, W x)) he)

def density (H : Vec ι × Vec ι → ℂ) (W : Domain ι → Vec ι) (x : Domain ι) : ℂ :=
  onGraph H W x * jac spatial W x

def flux (H : Vec ι × Vec ι → ℂ) (W : Domain ι → Vec ι) (i : ι) (x : Domain ι) : ℂ :=
  onGraph H W x * jac (update spatial i time) W x

theorem density_diff {H : Vec ι × Vec ι → ℂ} {W : Domain ι → Vec ι}
    (hH : Differentiable ℂ H) (hw : ContDiff ℝ 2 W) :
    Differentiable ℝ (density H W) :=
  (graph_diff hH hw).mul (jac_diff spatial hw)

theorem flux_diff {H : Vec ι × Vec ι → ℂ} {W : Domain ι → Vec ι}
    (hH : Differentiable ℂ H) (hw : ContDiff ℝ 2 W) (i : ι) :
    Differentiable ℝ (flux H W i) :=
  (graph_diff hH hw).mul (jac_diff (update spatial i time) hw)

/-- Pointwise identity for an arbitrary holomorphic top form.
No condition of nondegeneracy is imposed on the graph. -/
theorem density_divergence {H : Vec ι × Vec ι → ℂ} {W : Domain ι → Vec ι}
    (hH : Differentiable ℂ H) (hw : ContDiff ℝ 2 W) (x : Domain ι) :
    fderiv ℝ (density H W) x (1,0) = ∑ i, along (spatial i) (flux H W i) x := by
  let L := (fderiv ℂ H (x.2, W x)).comp (ContinuousLinearMap.inr ℂ (Vec ι) (Vec ι))
  have ht : along time (onGraph H W) x = L (along time W x) :=
    along_graph hH hw x time (along_time_base x)
  have hs : ∀ i, along (spatial i) (onGraph H W) x = L (along (spatial i) W x) :=
    fun i => along_graph hH hw x _ (along_spatial_base x i)
  have hh := graph_divergence spatial time hw x (graph_diff hH hw x) L ht hs
  rw [time, along_real] at hh
  exact hh

end

end NearTransversals.Contour
