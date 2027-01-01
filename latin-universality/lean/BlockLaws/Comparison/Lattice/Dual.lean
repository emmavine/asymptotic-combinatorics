module

public import BlockLaws.Comparison.Lattice.Radius
public import BlockLaws.Covariance.Tensor

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset Matrix BlockLaws.Covariance

noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {B : Matrix α α ℝ} {K s : ℝ}

def dual (B : Matrix α α ℝ) (x : α → ℝ) : ℝ := x ⬝ᵥ B⁻¹.mulVec x

theorem dual_estimate (hu : IsUnit B.det) (hc : Coercive B K) (hk : 0 < K) (x : α → ℝ) :
    0 ≤ dual B x ∧ dual B x ≤ K * energy x := by
  let w := B⁻¹.mulVec x
  have he : form B w = dual B x := by
    rw [← q_eq_form,Gaussian.q]
    have hw : B.mulVec w = x := inverse_solve hu _
    rw [hw,dotProduct_comm]
    rfl
  have hw := hc w
  rw [he] at hw
  refine ⟨nonneg_of_mul_nonneg_right ((energy_nonneg _).trans hw) hk,?_⟩
  have h : 2*K*dual B x ≤ K^2*energy x + energy w := by
    change 2*K*(x ⬝ᵥ w) ≤ _
    unfold dotProduct energy
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a _
    linarith [sq_nonneg (K*x a-w a)]
  apply le_of_mul_le_mul_left _ hk
  linarith

theorem dual_line (B : Matrix α α ℝ) (x y : α → ℝ) (a : ℝ) :
    dual B (x + a • y) = dual B x + a*(x ⬝ᵥ B⁻¹.mulVec y + y ⬝ᵥ B⁻¹.mulVec x) +
      a^2 * dual B y := by
  simp only [dual,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

/-- Two evaluations of a nonnegative quadratic polynomial bound the mixed term.
    The large gap between the exponents 108 and 320 allows a direct estimate. -/
theorem dual_shift (hu : IsUnit B.det) (hc : Coercive B K) (hk : 0 < K) (hs : 3 ≤ s)
    (x y : α → ℝ) (hx : dual B x ≤ s^14) (hy : (s^36)^2 * dual B y ≤ 1) :
    |dual B (x+y) - dual B x| ≤ 1 / s^21 := by
  have hs' : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have h₀ := (dual_estimate hu hc hk y).1
  have h₁ := (dual_estimate hu hc hk (x + s^36 • y)).1
  have h₂ := (dual_estimate hu hc hk (x + (-(s^36)) • y)).1
  rw [dual_line] at h₁ h₂
  rw [neg_sq] at h₂
  have h₃ : s^36 * dual B y ≤ 1 := by
    have hm : s^36 ≤ (s^36)^2 := le_self_pow₀ (one_le_pow₀ hs') (by decide)
    exact (mul_le_mul_of_nonneg_right hm h₀).trans hy
  have h₄ : 0 ≤ s^36 * dual B y := by positivity
  have he := dual_line B x y 1
  rw [one_smul] at he
  apply le_of_mul_le_mul_left _ (pow_pos hs0 36)
  calc
    _ ≤ s^14 + 2 := by
      rw [he,← abs_of_pos (pow_pos hs0 36),← abs_mul,abs_le]
      constructor <;> linarith
    _ ≤ s^15 := by
      have hh : 1 ≤ s^14 := one_le_pow₀ hs'
      linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ s^14 by positivity)]
    _ = _ := by field_simp

end
end BlockLaws.Comparison.Lattice
