module

public import SteinerMaxima.Kernels.Residues

@[expose] public section

/-! Linearity of the ordered evaluations and pure powers. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

theorem line_add (p q X : Phase n) :
    T1 (fun i => p i + q i) X = T1 p X + T1 q X := by
  simp only [T1,smul_eq_mul,add_mul,sum_add_distrib]

theorem line_sub (p q X : Phase n) :
    T1 (fun i => p i - q i) X = T1 p X - T1 q X := by
  simp only [T1,smul_eq_mul,sub_mul,sum_sub_distrib]

theorem line_left (p X : Phase n) (c : ℂ) :
    T1 (fun i => c * p i) X = c * T1 p X := by
  simp only [T1,smul_eq_mul,mul_assoc,mul_sum]

theorem line_right (p X : Phase n) (c : ℂ) :
    T1 (fun i => p i * c) X = c * T1 p X := by
  rw [← line_left]
  exact congrArg (fun q => T1 q X) (funext fun i => mul_comm _ _)

theorem bilinear_add (B R : Vec2 n) (X : Phase n) :
    T2 (fun i j => B i j + R i j) X = T2 B X + T2 R X := by
  simp only [T2,line_add,mul_add,sum_add_distrib]

theorem bilinear_sub (B R : Vec2 n) (X : Phase n) :
    T2 (fun i j => B i j - R i j) X = T2 B X - T2 R X := by
  simp only [T2,line_sub,mul_sub,sum_sub_distrib]

theorem bilinear_scale (B : Vec2 n) (X : Phase n) (c : ℂ) :
    T2 (fun i j => c * B i j) X = c * T2 B X := by
  simp only [T2,line_left,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cubic_add (C S : Vec3 n) (X : Phase n) :
    T3 (fun i j k => C i j k + S i j k) X = T3 C X + T3 S X := by
  simp only [T3,bilinear_add,mul_add,sum_add_distrib]

theorem cubic_sub (C S : Vec3 n) (X : Phase n) :
    T3 (fun i j k => C i j k - S i j k) X = T3 C X - T3 S X := by
  simp only [T3,bilinear_sub,mul_sub,sum_sub_distrib]

theorem cubic_scale (C : Vec3 n) (X : Phase n) (c : ℂ) :
    T3 (fun i j k => c * C i j k) X = c * T3 C X := by
  simp only [T3,bilinear_scale,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem quartic_sub (D Q : Vec4 n) (X : Phase n) :
    T4 (fun i j k l => D i j k l - Q i j k l) X = T4 D X - T4 Q X := by
  simp only [T4,cubic_sub,mul_sub,sum_sub_distrib]

theorem quartic_scale (D : Vec4 n) (X : Phase n) (c : ℂ) :
    T4 (fun i j k l => c * D i j k l) X = c * T4 D X := by
  simp only [T4,cubic_scale,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum_weighted (p X : Phase n) (c : ℂ) :
    ∑ i, X i * (p i * c) = T1 p X * c := by
  rw [T1,sum_mul]
  exact sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring

theorem plane_eval (p X : Phase n) : T2 (plane p) X = (T1 p X)^2 := by
  unfold plane
  simp only [T2,line_left,sum_weighted,sq]

theorem cube_eval (p X : Phase n) : T3 (cube p) X = (T1 p X)^3 := by
  unfold cube
  simp only [T3,bilinear_scale,sum_weighted,plane_eval]
  ring

theorem fourth_eval (p X : Phase n) : T4 (fourth p) X = (T1 p X)^4 := by
  unfold fourth
  simp only [T4,cubic_scale,sum_weighted,cube_eval]
  ring

end

end SteinerMaxima.Kernels
