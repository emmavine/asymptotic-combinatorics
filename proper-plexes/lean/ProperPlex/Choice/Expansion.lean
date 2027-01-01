module

public import ProperPlex.Choice.Peak

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

variable {H : Type} [AddCommGroup H] [Fintype H] (R : Balls H) (C : Characters H)

namespace Characters

/-- A coefficient of a power of the squared Fourier modulus, without normalization. -/
noncomputable def kernel (A : Finset H) (l : ℕ) (u : H) : ℂ :=
  ∑ a, ((C.coeff A a * conj (C.coeff A a)) ^ l) * C.phase a u

theorem kernel_succ (A : Finset H) (l : ℕ) (u : H) :
    C.kernel A (l+1) u = ∑ x ∈ A, ∑ y ∈ A, C.kernel A l (u + (x-y)) := by
  unfold kernel
  conv_rhs =>
    enter [2, x]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [sub_eq_add_neg, C.add, C.neg]
  rw [pow_succ]
  let w := (C.coeff A a * conj (C.coeff A a)) ^ l * C.phase a u
  calc
    _ = w * ((∑ x ∈ A, C.phase a x) * conj (∑ x ∈ A, C.phase a x)) := by
      dsimp [w,coeff]
      ring
    _ = _ := by
      rw [map_sum, sum_mul, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro y _
      dsimp [w]
      ring

theorem vanishing (i l : ℕ) (u : H) (hu : ¬ R.mem (l * (i+i)) u) :
    C.kernel (R.level i) l u = 0 := by
  induction l generalizing u with
  | zero =>
    have hne : u ≠ 0 := by rintro rfl; exact hu (R.origin _)
    simpa [kernel] using C.cancel u hne
  | succ l ih =>
    rw [C.kernel_succ]
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ih _ ?_
    intro h
    apply hu
    rw [Nat.succ_mul]
    simpa using R.sub h (R.sub (R.mem_level.mp hx) (R.mem_level.mp hy))

end Characters

end ProperPlex.Transfer
