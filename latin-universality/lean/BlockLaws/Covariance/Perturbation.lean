module

public import BlockLaws.Covariance.Tensor

/-!
# Perturbing a quadratic form before adding the last colour

An entrywise error costs one factor of the number of pair coordinates.
A relative error survives a further categorical tensor product unchanged.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset
noncomputable section

variable {α : Type} [Fintype α] {B E : α → α → ℝ} {ε τ : ℝ} {k : ℕ}

/-- An entrywise perturbation controls the form in terms of its coordinate energy. -/
theorem form_error (hε : 0 ≤ ε) (he : ∀ a b, |E a b - B a b| ≤ ε) (x : α → ℝ) :
    |form E x - form B x| ≤ ε * (Fintype.card α : ℝ) * energy x := by
  have hs : (∑ a, |x a|) ^ 2 ≤ (Fintype.card α : ℝ) * energy x := by
    simpa [energy] using
      Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset α) (fun _ => (1 : ℝ)) (fun a => |x a|)
  simp only [form, ← sum_sub_distrib, ← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a, ∑ b, ε * (|x a| * |x b|) := by
      refine sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun b _ => ?_
      rw [abs_mul, abs_mul, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (he a b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = ε * (∑ a, |x a|) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hs hε

/-- Average the comparison before estimating the smallest eigenvalue of any
additional factor. This is the step that avoids two extra powers of h. -/
theorem extend_relative {r : Colour k → ℝ} (hr : IsLaw r)
    (he : ∀ y, |form E y - form B y| ≤ τ * form B y) (x : α × Fin k → ℝ) :
    |form (extend E r) x - form (extend B r) x| ≤ τ * form (extend B r) x := by
  rw [extend_moment E hr, extend_moment B hr, ← avg_smul]
  simp only [avg, ← sum_sub_distrib, ← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun c _ => ?_
  rw [abs_mul, abs_of_nonneg (hr.1 c)]
  exact mul_le_mul_of_nonneg_left (he (project r x c)) (hr.1 c)

/-- The pair space has D i j coordinates and i,j are at most h. -/
theorem pair_card {D i j : ℕ} {h : ℝ} {p : Colour i → ℝ} {q : Colour j → ℝ}
    (hp : IsLaw p) (hq : IsLaw q)
    (hmp : ∀ a, 1 ≤ h * p a) (hmq : ∀ a, 1 ≤ h * q a) :
    (Fintype.card (Pair D i j) : ℝ) ≤ D * h ^ 2 := by
  have hi := colour_card hp hmp
  have hj := colour_card hq hmq
  simp only [Pair, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hi hj (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hi)) (Nat.cast_nonneg _)

end
end BlockLaws.Covariance
