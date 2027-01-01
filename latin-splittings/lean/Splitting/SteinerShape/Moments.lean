module

/- Adapted from ProperPlex/SteinerArithmetic/Moments.lean of the library ProperPlex. -/

public import Splitting.SteinerShape.Turns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sum of the reflection errors forces a large low moment -/

@[expose] public section

noncomputable section

namespace Splitting.SteinerShape

open scoped ComplexConjugate
open Finset

/-- Error in reflection of all points other than the chosen one. -/
def defect (S z : ℂ) : ℂ := (S - z) - conj z * (conj S - conj z)

theorem cubic_identity (S z : ℂ) (hz : ‖z‖ = 1) :
    z ^ 3 - S * z ^ 2 + conj S * z - 1 = -(z ^ 2) * defect S z := by
  calc
    _ = z ^ 3 - S * z ^ 2 + conj S * z * (z * conj z) - (z * conj z) ^ 2 := by
      rw [mul_conj_unit hz]
      ring
    _ = _ := by unfold defect; ring

variable {n : ℕ}

/-- The t-th power sum, with no normalization. -/
def moment (z : Fin n → ℂ) (t : ℕ) : ℂ := ∑ v, z v ^ t

@[simp] theorem moment_one (z : Fin n → ℂ) : moment z 1 = ∑ v, z v := by
  simp [moment]

theorem sum_defect (z : Fin n → ℂ) (S : ℂ) (hS : S = ∑ v, z v) :
    (∑ v, defect S (z v)) = ((n : ℂ) - 1) * S - conj S ^ 2 + conj (moment z 2) := by
  calc
    _ = ∑ v, (S - z v - conj S * conj (z v) + conj (z v ^ 2)) := by
      refine sum_congr rfl fun v _ => ?_
      unfold defect
      rw [map_pow]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← map_sum, ← hS]
      unfold moment
      rw [map_sum]
      ring

theorem sum_cubic (z : Fin n → ℂ) (hz : ∀ v, ‖z v‖ = 1)
    (S : ℂ) (hS : S = ∑ v, z v) :
    (∑ v, -(z v ^ 2) * defect S (z v)) =
      moment z 3 - S * moment z 2 + conj S * S - (n : ℂ) := by
  calc
    _ = ∑ v, (z v ^ 3 - S * z v ^ 2 + conj S * z v - 1) :=
      sum_congr rfl fun v _ => (cubic_identity S _ (hz v)).symm
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        ← hS, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rfl

theorem first_ineq (z : Fin n → ℂ) (S : ℂ) (hS : S = ∑ v, z v)
    {D : ℝ} (hd : (∑ v, ‖defect S (z v)‖) ≤ D) :
    ((n : ℝ) - 1) * ‖S‖ ≤ ‖S‖ ^ 2 + ‖moment z 2‖ + D := by
  have hb : ‖((n : ℂ) - 1) * S - conj S ^ 2 + conj (moment z 2)‖ ≤ D := by
    rw [← sum_defect z S hS]
    exact (norm_sum_le _ _).trans hd
  calc
    _ ≤ ‖((n : ℂ) - 1) * S‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using norm_sub_norm_le (n : ℂ) 1) (norm_nonneg _)
    _ = ‖(conj S ^ 2 - conj (moment z 2)) +
        (((n : ℂ) - 1) * S - conj S ^ 2 + conj (moment z 2))‖ := by congr 1; ring
    _ ≤ ‖conj S ^ 2 - conj (moment z 2)‖ + D :=
      (norm_add_le _ _).trans (add_le_add le_rfl hb)
    _ ≤ _ := by
      apply add_le_add_left
      have h := norm_sub_le (conj S ^ 2) (conj (moment z 2))
      rw [norm_pow, Complex.norm_conj, Complex.norm_conj] at h
      exact h

theorem third_ineq (z : Fin n → ℂ) (hz : ∀ v, ‖z v‖ = 1) (S : ℂ) (hS : S = ∑ v, z v)
    {D : ℝ} (hd : (∑ v, ‖defect S (z v)‖) ≤ D) :
    (n : ℝ) ≤ ‖moment z 3‖ + ‖S‖ * ‖moment z 2‖ + ‖S‖ ^ 2 + D := by
  let T := moment z 3 - S * moment z 2 + conj S * S
  have hb : ‖T - (n : ℂ)‖ ≤ D := by
    unfold T
    rw [← sum_cubic z hz S hS]
    refine le_trans (norm_sum_le _ _) ?_
    simpa [norm_mul, norm_pow, hz] using hd
  have ht : ‖T‖ ≤ ‖moment z 3‖ + ‖S‖ * ‖moment z 2‖ + ‖S‖ ^ 2 := by
    unfold T
    have hu := (norm_add_le (moment z 3 - S * moment z 2) (conj S * S)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    simpa only [norm_mul, Complex.norm_conj, pow_two] using hu
  calc
    _ = ‖(n : ℂ)‖ := by simp
    _ = ‖T - (T - (n : ℂ))‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ht hb)

/-- The first three power sums cannot all have norm at most n / 10. -/
theorem large_moment (z : Fin n → ℂ) (hz : ∀ v, ‖z v‖ = 1)
    (hn : 10 ≤ (n : ℝ))
    (hd : (∑ v, ‖defect (moment z 1) (z v)‖) ≤ (n : ℝ) / 10) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 3 ∧ (n : ℝ) / 10 < ‖moment z t‖ := by
  by_contra! h
  have h₁ := h 1 le_rfl (by decide)
  have h₂ := h 2 (by decide) (by decide)
  have h₃ := h 3 (by decide) le_rfl
  have hlow := first_ineq z _ (moment_one z) hd
  have hhigh := third_ineq z hz _ (moment_one z) hd
  have hsmall : ‖moment z 1‖ ≤ 1 := by
    by_contra! hlarge
    have ha := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (moment z 1))
    have hb := mul_le_mul_of_nonneg_left hlarge.le (show 0 ≤ 9 * (n : ℝ) / 10 - 1 by linarith)
    linarith only [hn, ha, hb, hlow, h₂]
  have ha := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (moment z 2))
  have hb := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
  linarith only [hn, ha, hb, hhigh, h₂, h₃]

end Splitting.SteinerShape

end
