module

public import SteinerMaxima.Kernels.Evaluation
public import SteinerMaxima.Kernels.Centered
public import SteinerMaxima.Kernels.Moments

@[expose] public section

/-! The polynomial identity with the original Euclidean normalization. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

theorem axis_eval (v z : Vec (Fin n)) :
    T1 (axis (Directions.scaled v)) (Directions.scaled z) = (n:ℂ)*herm v z := by
  rw [T1,herm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [axis,smul_eq_mul,Directions.scaled,Directions.scaled,map_mul,Complex.conj_ofReal,← Laws.root_sq n]
  ring

theorem formula_three (hn : 0 < n) (E : System n) (v : Vec (Fin n)) (B : Vec2 n) :
    Formula 3 E v
      (rows3 (Directions.scaled v) (value (Laws.completion 3 E) v) B (raw3 E)) := by
  intro z
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [formula3 hn]
  unfold rows3
  rw [array2,array3,array_short,bilinear_scale,cubic_scale,eval_residue3,axis_eval]
  have hz : T4 (0 : Vec4 n) (Directions.scaled z) = 0 := by simp [T4,T3,T2,T1]
  rw [hz]
  norm_num
  field_simp
  ring

theorem formula_four (hn : 0 < n) (E : System n) (v : Vec (Fin n)) (B : Vec2 n) (C : Vec3 n) :
    Formula 4 E v
      (rows4 (Directions.scaled v) (value (Laws.completion 4 E) v) B C (raw4 E)) := by
  intro z
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [formula4 hn]
  unfold rows4
  rw [array2,array3,array4,bilinear_scale,cubic_scale,quartic_scale,eval_residue4,axis_eval]
  norm_num
  field_simp
  ring

end

end SteinerMaxima.Kernels
