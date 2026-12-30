module

public import PerfectCovers.Directions.OrthogonalBound
public import PerfectCovers.Directions.Phases

@[expose] public section

/-! The remaining scalar constraint is fixed by positivity of the critical value. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox NearTransversals.Geometry

namespace Directions

variable {n : ℕ} {u z q : Point n} {ε : ℝ} {w : Array3 n}

theorem stationary_real (hn : 0 < n) (hu : Peak w ε u) :
    form w u = (‖form w u‖ : ℂ) := by
  calc
    form w u = cubic w (scaled u) := form_scaled hn _ _
    _ = _ := (hu.2.frame hn).cubic_eq

theorem aligned_phases (hu : UnitBlocks u) (hz : UnitBlocks z)
    (h : ∀ i, normalMass u z i = 0) :
    (∀ i, ‖overlap u z i‖ = 1) ∧ z = rescale (overlap u z) u := by
  constructor
  · intro i
    have hh := hu.perp_mass hz i
    rw [show energy (perp u z i) = 0 from h i] at hh
    nlinarith only [hh,norm_nonneg (overlap u z i)]
  funext p
  obtain ⟨i,x⟩ := p
  have hh : ‖perp u z i x‖^2 ≤ normalMass u z i :=
    single_le_sum (f := fun y => ‖perp u z i y‖^2) (fun _ _ => sq_nonneg _) (mem_univ x)
  rw [h] at hh
  have he : normalPart u z (i,x) = 0 := norm_le_zero_iff.mp
    (show ‖perp u z i x‖ ≤ 0 by nlinarith)
  rw [normal_split u z i x,he,zero_add,mul_comm]
  rfl

theorem unique (hw : Polystochastic w) (hn : 0 < n) (he : 0 ≤ ε) (hs : ε ≤ 1/10000) :
    Unique w ε := by
  intro u z hu hz
  constructor
  · intro hd
    obtain ⟨ha,hb⟩ := aligned_phases hu.1.1 hz.1.1 (normal_vanishes hw hn hu hz he hs hd)
    have hh : form w z = (∏ i, overlap u z i) * form w u := by
      exact (congrArg (form w) hb).trans (rescale_form _ _ _)
    have heq : ‖form w z‖ = ‖form w u‖ := by
      simpa only [norm_mul,norm_prod,ha,prod_const_one,one_mul] using congrArg norm hh
    have hne : (‖form w u‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.2.2.1.ne'
    refine ⟨overlap u z,ha,?_,fun i x => congrFun hb (i,x)⟩
    rw [stationary_real hn hz,stationary_real hn hu,heq] at hh
    exact mul_right_cancel₀ hne (hh.symm.trans (one_mul _).symm)
  · intro h hd
    have hh := hd 0
    rw [h.overlap_norm hu.1.1] at hh
    linarith

end Directions

end

end PerfectCovers
