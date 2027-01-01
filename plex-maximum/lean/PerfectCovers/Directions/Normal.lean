module

public import PerfectCovers.Directions.Bridge

@[expose] public section

/-! Contraction of the critical equations in the orthogonal directions. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox NearTransversals.Geometry

namespace Directions

variable {n : ℕ} {u z q : Point n} {ε : ℝ} {w : Array3 n}

/-- All three orthogonal remainders at once. -/
def normalPart (u z : Point n) : Point n := fun p => perp u z p.1 p.2

def normalMass (u z : Point n) (i : Fin 3) := energy (perp u z i)

theorem normal_split (u z : Point n) (i : Fin 3) (x : Fin n) :
    z (i,x) = normalPart u z (i,x) + u (i,x) * overlap u z i := by
  exact (congrFun (perp_add u z i) x).symm

theorem normal_orth (hu : UnitBlocks u) (z : Point n) (i : Fin 3) :
    overlap u (normalPart u z) i = 0 := by
  change herm (block u i) (block z i - parallelPart u z i) = 0
  rw [herm_sub,parallel_eq,herm_right,herm_self,show energy (block u i) = 1 from hu i,
    Complex.ofReal_one,mul_one]
  exact sub_self _

theorem normal_inner (hu : UnitBlocks u) (z : Point n) (i : Fin 3) :
    overlap (normalPart u z) z i = (normalMass u z i : ℂ) := by
  change herm (perp u z i) (block z i) = (energy (perp u z i) : ℂ)
  rw [← perp_add u z i,herm_add,hu.orth,herm_self,add_zero]

theorem single_mass (hw : Polystochastic w) (hn : 0 < n) (q : Point n) (i : Fin 3) :
    energy (singleLift w i q) = energy (block q i) := by
  apply Complex.ofReal_injective
  rw [← herm_self,single_inner hw hn,show overlap q q i = herm (block q i) (block q i) by rfl,
    herm_self,Complex.conj_ofReal]

theorem double_mass (hw : Polystochastic w) (q : Point n) (i : Fin 3) :
    energy (doubleLift w i q) = energy (block q (i+1)) * energy (block q (i+2)) := by
  apply Complex.ofReal_injective
  have hh (j : Fin 3) : overlap q q j = (energy (block q j):ℂ) := herm_self _
  rw [← herm_self,double_inner hw,hh,hh,Complex.ofReal_mul]

def partialEval (w : Array3 n) (i : Fin 3) (u z : Point n) : ℂ :=
  herm (singleLift w i u) (doubleLift w i z)

theorem partial_eval_sum (hw : Polystochastic w) (i : Fin 3) (u z : Point n) :
    partialEval w i u z = ∑ v : Box n,
      (raw w v:ℂ) * (u (i,v i) / (Real.sqrt n:ℂ) *
        (z (i+1,v (i+1)) * z (i+2,v (i+2)))) := by
  simp only [partialEval,herm,singleLift,doubleLift,root_prod hw,map_div₀,
    Complex.conj_ofReal,starRingEnd_self_apply]

theorem normal_expansion (hw : Polystochastic w) (i : Fin 3) (u z : Point n) :
    let r := normalPart u z
    partialEval w i r z =
      partialEval w i r r +
      overlap u z (i+1) * partialEval w (i+1) u r +
      overlap u z (i+2) * partialEval w (i+2) u r +
      overlap u z (i+1) * overlap u z (i+2) * partialEval w i r u := by
  dsimp only
  simp only [partial_eval_sum hw,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have h11 : i+1+1 = i+2 := by revert i; decide
  have h12 : i+1+2 = i := by revert i; decide
  have h21 : i+2+1 = i := by revert i; decide
  have h22 : i+2+2 = i+1 := by revert i; decide
  rw [h11,h12,h21,h22,normal_split u z (i+1),normal_split u z (i+2)]
  ring

theorem projected_equation (hw : Polystochastic w) (hu : Peak w ε u) (hz : Peak w ε z)
    (i : Fin 3) :
    (‖form w z‖:ℂ) * (normalMass u z i : ℂ) =
      form w (normalPart u z) +
      overlap u z (i+1) * partialEval w (i+1) u (normalPart u z) +
      overlap u z (i+2) * partialEval w (i+2) u (normalPart u z) := by
  have hh := normal_expansion hw i u z
  dsimp only [partialEval] at hh
  rw [lift_stationary hw hz.2,normal_inner hu.1.1,Complex.conj_ofReal,lift_form hw,
    lift_stationary hw hu.2,overlap_flip (normalPart u z) u i,normal_orth hu.1.1,map_zero,map_zero,
    mul_zero,mul_zero,add_zero] at hh
  exact hh

end Directions

end

end PerfectCovers
