module

public import SteinerMaxima.Kernels.Linear

@[expose] public section

/-! Transverse terms in the polynomial evaluated on a single vector. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

theorem eval_two (p q X : Phase n) : T2 (oneOfTwo p q) X = 2*T1 p X*T1 q X := by
  unfold oneOfTwo
  simp only [T2,line_add,line_left,line_right,mul_add,sum_add_distrib,sum_weighted]
  ring

theorem eval_three (p : Phase n) (B : Vec2 n) (X : Phase n) :
    T3 (oneOfThree p B) X = 3*T1 p X*T2 B X := by
  unfold oneOfThree
  simp only [T3,bilinear_add,bilinear_scale,eval_two,mul_add,sum_add_distrib,sum_weighted]
  rw [show 3*T1 p X*T2 B X = T1 p X*T2 B X + 2*T1 p X*T2 B X by ring]
  congr 1
  rw [T2,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eval_four (p : Phase n) (C : Vec3 n) (X : Phase n) :
    T4 (oneOfFour p C) X = 4*T1 p X*T3 C X := by
  unfold oneOfFour
  simp only [T4,cubic_add,cubic_scale,eval_three,mul_add,sum_add_distrib,sum_weighted]
  rw [show 4*T1 p X*T3 C X = T1 p X*T3 C X + 3*T1 p X*T3 C X by ring]
  congr 1
  rw [T3,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eval_pairs (p : Phase n) (B : Vec2 n) (X : Phase n) :
    T4 (twoOfFour p B) X = 6*(T1 p X)^2*T2 B X := by
  have he (i : Fin n) : T3 (oneOfThree (B i) (plane p)) X =
      3*(T1 p X)^2*T1 (B i) X := by rw [eval_three,plane_eval]; ring
  unfold twoOfFour
  simp only [T4,cubic_add,cubic_scale,he,mul_add,sum_add_distrib,sum_weighted]
  rw [eval_three]
  rw [show 6*(T1 p X)^2*T2 B X =
    T1 p X*(3*T1 p X*T2 B X) + 3*(T1 p X)^2*T2 B X by ring]
  congr 1
  rw [T2,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eval_residue3 (p : Phase n) (a : ℝ) (R : Vec2 n) (C : Vec3 n) (X : Phase n) :
    T3 (residue3 p a R C) X = T3 C X - 3*T1 p X*T2 R X - (a:ℂ)*(T1 p X)^3 := by
  unfold residue3
  rw [cubic_sub,cubic_sub,cubic_scale,eval_three,cube_eval]

theorem eval_residue4 (p : Phase n) (a : ℝ) (R : Vec2 n) (S : Vec3 n) (D : Vec4 n)
    (X : Phase n) :
    T4 (residue4 p a R S D) X = T4 D X - 4*T1 p X*T3 S X - 6*(T1 p X)^2*T2 R X -
      (a:ℂ)*(T1 p X)^4 := by
  unfold residue4
  rw [quartic_sub,quartic_sub,quartic_sub,quartic_scale,eval_four,eval_pairs,fourth_eval]

end

end SteinerMaxima.Kernels
