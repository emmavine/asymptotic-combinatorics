module

public import BlockLaws.Comparison.Lattice.Dual

@[expose] public section

namespace BlockLaws.Boxes
open Finset Matrix BlockLaws.Covariance BlockLaws.Comparison.Lattice

noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {B : Matrix α α ℝ} {K b : ℝ}

/-- The two signs of the cross term are bounded using nonnegativity at
    w + b v and w - b v. No inverse power of b occurs. -/
theorem dual_difference (hu : IsUnit B.det) (hc : Coercive B K) (hk : 0 < K)
    (hb : 0 < b) (hb' : b ≤ 1) (v w : α → ℝ) (hw : dual B w ≤ b^2) :
    |dual B (v+w) - dual B v| ≤ b * (dual B v + 2) := by
  have hw₀ := (dual_estimate hu hc hk w).1
  have h₁ := (dual_estimate hu hc hk (w + b • v)).1
  have h₂ := (dual_estimate hu hc hk (w + (-b) • v)).1
  rw [dual_line] at h₁ h₂
  rw [neg_sq] at h₂
  have hb₁ := (mul_le_of_le_one_left hw₀ hb').trans hw
  have hb₀ : 0 ≤ b * dual B w := mul_nonneg hb.le hw₀
  have he := dual_line B v w 1
  rw [one_smul] at he
  apply le_of_mul_le_mul_left _ hb
  rw [he,← abs_of_pos hb,← abs_mul,abs_le]
  simp only [abs_of_pos hb]
  constructor <;> linarith

theorem dual_halfway (hu : IsUnit B.det) (hc : Coercive B K) (hk : 0 < K)
    (v w : α → ℝ) (hw : dual B w ≤ 1) :
    dual B ((1/2:ℝ) • v+w) ≤ dual B v / 2 + 2 := by
  have h := (dual_estimate hu hc hk (w + (-(1/2:ℝ)) • v)).1
  rw [dual_line] at h
  rw [add_comm,dual_line]
  linarith

theorem small_vector (hu : IsUnit B.det) (hc : Coercive B K) (hk : 0 < K)
    (v : α → ℝ) {P : ℝ} (hv : ∀ a, |v a| ≤ P) :
    dual B v ≤ ((1 + K * Fintype.card α) * P)^2 := by
  have hh : energy v ≤ Fintype.card α * P^2 := by
    calc
      _ ≤ ∑ _ : α, P^2 := by
        apply sum_le_sum
        intro a _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv a) _
      _ = _ := by simp
  have ht : K * Fintype.card α ≤ (1 + K * Fintype.card α)^2 := by
    nlinarith [sq_nonneg (K * Fintype.card α),show 0 ≤ K * Fintype.card α by positivity]
  apply (dual_estimate hu hc hk v).2.trans
  apply (mul_le_mul_of_nonneg_left hh hk.le).trans
  rw [← mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

end
end BlockLaws.Boxes
