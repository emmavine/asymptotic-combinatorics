module

public import SteinerMaxima.Tensor.Basic

@[expose] public section

/-! Invariance under a shift in the contracted direction. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift

namespace Tensor

variable {n : ℕ}
variable {R : Type*} [Ring R] [Algebra ℂ R] {u : Phase n}

lemma cancel_one {t : Vec1 n} (e : ∑ x, t x * u x = 0) (X : Fin n → R) (B : R) :
    T1 t (fun x => X x - u x • B) = T1 t X := by
  simp only [T1, smul_sub, smul_smul, sum_sub_distrib, ← sum_smul, e, zero_smul, sub_zero]

lemma contract_two {t : Vec2 n} (s : Sym2 t) (e : ∀ x, ∑ y, t x y * u y = 0)
    (X : Fin n → R) : ∑ x, u x • T1 (t x) X = 0 := by
  simp only [T1, smul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  calc
    _ = ∑ x, (t y x * u x) • X y := by
      exact sum_congr rfl fun x _ => by rw [smul_smul, s x y, mul_comm]
    _ = 0 := by rw [← sum_smul, e y, zero_smul]

lemma contract_three {t : Vec3 n} (s : Sym3 t)
    (e : ∀ x y, ∑ w, t x y w * u w = 0)
    (X : Fin n → R) : ∑ x, u x • T2 (t x) X = 0 := by
  simp only [T2, smul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  calc
    _ = X y * (∑ x, u x • T1 (t y x) X) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [s.swap x y, mul_smul_comm]
    _ = 0 := by rw [contract_two (s.tail y) (e y), mul_zero]

lemma contract_four {t : Vec4 n} (s : Sym4 t)
    (e : ∀ x y z, ∑ w, t x y z w * u w = 0)
    (X : Fin n → R) : ∑ x, u x • T3 (t x) X = 0 := by
  simp only [T3, smul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  calc
    _ = X y * (∑ x, u x • T2 (t y x) X) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [s.swap x y, mul_smul_comm]
    _ = 0 := by rw [contract_three (s.tail y) (e y), mul_zero]

lemma cancel_two {t : Vec2 n} (s : Sym2 t)
    (e : ∀ x, ∑ w, t x w * u w = 0)
    (X : Fin n → R) (B : R) :
    T2 t (fun x => X x - u x • B) = T2 t X := by
  calc
    _ = ∑ x, (X x - u x • B) * T1 (t x) X := by
      rw [T2]
      exact sum_congr rfl fun x _ => by rw [cancel_one (e x)]
    _ = T2 t X := by
      simp only [sub_mul, sum_sub_distrib, smul_mul_assoc, ← mul_smul_comm, ← mul_sum,
        contract_two s e, mul_zero, sub_zero, T2]

lemma cancel_three {t : Vec3 n} (s : Sym3 t)
    (e : ∀ x y, ∑ w, t x y w * u w = 0)
    (X : Fin n → R) (B : R) :
    T3 t (fun x => X x - u x • B) = T3 t X := by
  calc
    _ = ∑ x, (X x - u x • B) * T2 (t x) X := by
      rw [T3]
      exact sum_congr rfl fun x _ => by rw [cancel_two (s.tail x) (e x)]
    _ = T3 t X := by
      simp only [sub_mul, sum_sub_distrib, smul_mul_assoc, ← mul_smul_comm, ← mul_sum,
        contract_three s e, mul_zero, sub_zero, T3]

lemma cancel_four {t : Vec4 n} (s : Sym4 t)
    (e : ∀ x y z, ∑ w, t x y z w * u w = 0)
    (X : Fin n → R) (B : R) :
    T4 t (fun x => X x - u x • B) = T4 t X := by
  calc
    _ = ∑ x, (X x - u x • B) * T3 (t x) X := by
      rw [T4]
      exact sum_congr rfl fun x _ => by rw [cancel_three (s.tail x) (e x)]
    _ = T4 t X := by
      simp only [sub_mul, sum_sub_distrib, smul_mul_assoc, ← mul_smul_comm, ← mul_sum,
        contract_four s e, mul_zero, sub_zero, T4]

end Tensor

end

end SteinerMaxima
