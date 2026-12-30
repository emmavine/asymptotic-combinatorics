module

public import NearTransversals.Chord
public import NearTransversals.ScaledStationary
public import NearTransversals.AxisCover

@[expose] public section

/-! The one-coordinate and two-coordinate functions in the same weighted space of triples. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {u z : Point n} {w : Array3 n} {lam : ℝ}

def root (w : Array3 n) (v : Box n) : ℂ := √(raw w v)

def singleLift (w : Array3 n) (i : Fin 3) (u : Point n) (v : Box n) :=
  root w v * (conj (u (i,v i)) / (Real.sqrt n:ℂ))

def doubleLift (w : Array3 n) (i : Fin 3) (u : Point n) (v : Box n) :=
  root w v * (u (i+1,v (i+1)) * u (i+2,v (i+2)))

theorem root_prod (hw : Polystochastic w) (v : Box n) (a b : ℂ) :
    conj (root w v * a) * (root w v * b) = (raw w v:ℂ) * (conj a * b) := by
  have he : (root w v)^2 = (raw w v:ℂ) := by
    rw [root,← Complex.ofReal_pow,sq_sqrt (hw.raw_nonneg _)]
  rw [map_mul,show conj (root w v) = root w v by exact Complex.conj_ofReal _,← he]
  ring

theorem single_inner (hw : Polystochastic w) (hn : 0 < n) (i : Fin 3) (u z : Point n) :
    herm (singleLift w i u) (singleLift w i z) = conj (overlap u z i) := by
  rw [herm,box_sum i,overlap,map_sum]
  have hs : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine sum_congr rfl fun x _ => ?_
  simp only [singleLift,root_prod hw, put_first,map_div₀,starRingEnd_self_apply,
    Complex.conj_ofReal,← sum_mul,← Complex.ofReal_sum]
  have he (y : Fin n) : ∑ t, raw w (put i x y t) = 1 := (hw.wheel i).symbol x y
  simp only [map_mul,starRingEnd_self_apply,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.ofReal_one,
    div_mul_div_comm,← sq,sqrt_sq_complex]
  field_simp
  push_cast
  ring

theorem double_inner (hw : Polystochastic w) (i : Fin 3) (u z : Point n) :
    herm (doubleLift w i u) (doubleLift w i z) =
      overlap u z (i+1) * overlap u z (i+2) := by
  rw [herm,box_sum_last i,overlap,overlap,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have he : ∑ x, raw w (put i x y t) = 1 := (hw.wheel i).row y t
  simp only [doubleLift,root_prod hw,put_second,put_third,← sum_mul,
    ← Complex.ofReal_sum,he,Complex.ofReal_one]
  rw [map_mul]
  ring

theorem single_unit (hw : Polystochastic w) (hn : 0 < n) (hu : UnitBlocks u) (i : Fin 3) :
    energy (singleLift w i u) = 1 := by
  apply Complex.ofReal_injective
  rw [← herm_self,single_inner hw hn,overlap_self hu,map_one,Complex.ofReal_one]

theorem double_unit (hw : Polystochastic w) (hu : UnitBlocks u) (i : Fin 3) :
    energy (doubleLift w i u) = 1 := by
  apply Complex.ofReal_injective
  rw [← herm_self,double_inner hw,overlap_self hu,overlap_self hu,one_mul,Complex.ofReal_one]

theorem lift_form (hw : Polystochastic w) (i : Fin 3) (u : Point n) :
    herm (singleLift w i u) (doubleLift w i u) = form w u := by
  rw [herm,form_box,sum_div]
  refine sum_congr rfl fun v _ => ?_
  simp only [singleLift,doubleLift,root_prod hw,map_div₀,Complex.conj_ofReal,
    starRingEnd_self_apply,boxProd,triple_prod i]
  ring

theorem lift_mixed (hw : Polystochastic w) (i : Fin 3) (u z : Point n) :
    herm (singleLift w i u) (doubleLift w i z) =
      ∑ x, u (i,x) * form w (replaceBlock z i (Pi.single x 1)) := by
  rw [herm,box_sum i]
  simp only [singleLift,doubleLift,root_prod hw,map_div₀,Complex.conj_ofReal,
    starRingEnd_self_apply,put_first,put_second,put_third,form_coord,contract,wheel,sum_div,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem lift_stationary (hw : Polystochastic w) (hz : Stationary w z lam) (i : Fin 3)
    (u : Point n) : herm (singleLift w i u) (doubleLift w i z) =
      (lam:ℂ)*conj (overlap u z i) := by
  rw [lift_mixed hw,overlap,map_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [hz.2.2.2,map_mul,starRingEnd_self_apply]
  ring

end

end NearTransversals.Geometry
