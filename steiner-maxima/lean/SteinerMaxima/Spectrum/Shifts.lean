module

public import SteinerMaxima.Equations.Test

@[expose] public section

/-! Shifts of the degree index under the three tensor powers. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor

namespace Spectrum

variable {n : ℕ}

open Equations

lemma shift1 (a : Vec1 n) (F : Stream n) (q : ℕ) :
    T1 a Z F q = T1 a N (F (q+1)) := by
  simp only [T1, LinearMap.sum_apply, stream_sum, LinearMap.smul_apply, Pi.smul_apply, Z_apply]

lemma shift2 (a : Vec2 n) (F : Stream n) (q : ℕ) :
    T2 a Z F q = T2 a N (F (q+2)) := by
  simp only [T2, LinearMap.sum_apply, stream_sum, Module.End.mul_apply, Z_apply, shift1]

lemma shift3 (a : Vec3 n) (F : Stream n) (q : ℕ) :
    T3 a Z F q = T3 a N (F (q+3)) := by
  simp only [T3, LinearMap.sum_apply, stream_sum, Module.End.mul_apply, Z_apply, shift2]

lemma shift4 (a : Vec4 n) (F : Stream n) (q : ℕ) :
    T4 a Z F q = T4 a N (F (q+4)) := by
  simp only [T4, LinearMap.sum_apply, stream_sum, Module.End.mul_apply, Z_apply, shift3]

theorem shift (t : Table n) (F : Stream n) (q : ℕ) :
    W t F q = T2 (two t) N (F (q+2)) + T3 (three t) N (F (q+3)) +
      T4 (four t) N (F (q+4)) := by
  simp only [W, line, LinearMap.add_apply, Pi.add_apply, shift2, shift3, shift4]

theorem zero4 {R : Type*} [Ring R] [Algebra ℂ R] {t : Table n}
    (ht : four t = 0) (X : Fin n → R) : T4 (four t) X = 0 := by
  rw [ht]
  simp [T4,T3,T2,T1]

theorem pull (t : Table n) (u : Phase n) (f : ℕ → ℂ)
    (M : Module.End ℂ (Shift.Field n)) (H : Site n) (j q : ℕ) :
    (((j+1).factorial : ℕ) : ℂ) * M (X u t f (j+1) q) H ∅ =
      (j.factorial:ℂ) * (M * T2 (two t) N) (X u t f j (q+2)) H ∅ +
      (j.factorial:ℂ) * (M * T3 (three t) N) (X u t f j (q+3)) H ∅ +
      (j.factorial:ℂ) * (M * T4 (four t) N) (X u t f j (q+4)) H ∅ := by
  have he := congrArg (fun F : Stream n => M (F q) H ∅) (X_succ u t f j)
  simp only [Pi.smul_apply, map_smul, smul_eq_mul, shift, map_add, Pi.add_apply] at he
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm ((j:ℂ)+1),
    mul_assoc, he, mul_add, mul_add]
  rfl

end Spectrum

end

end SteinerMaxima
