module

public import SteinerMatchings.Scalar.Size

@[expose] public section

/-! An additional square-root decay for every excess index of at least three. -/

namespace SteinerMatchings.Scalar

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

variable {d R j n p M : ℕ} {C α t b τ H β K e : ℝ}

theorem scale_linear (d R n M : ℕ) :
    scale d R n M ≤ M * scale d R n 1 := by
  have he : scale d R n M = √(M:ℝ) * scale d R n 1 := by
    rw [scale, scale, ← Real.sqrt_mul (Nat.cast_nonneg M)]
    congr 1
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (scale_nonneg _ _ _ _)
  rw [Real.sqrt_le_iff]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast (show M ≤ M^2 by
    cases M with
    | zero => norm_num
    | succ k => nlinarith)⟩

theorem weighted_sq (q r : ℕ) (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    ((q+r:ℕ):ℝ)^2 * x^r ≤ (q:ℝ)^2 := by
  have he := weighted q r hq (by norm_num : (0:ℝ) ≤ 1/2) le_rfl
  calc
    _ ≤ ((q+r:ℕ):ℝ)^2 * (((1/2:ℝ)^2)^r) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx (by norm_num; linarith) _) (by positivity)
    _ = (((q+r:ℕ):ℝ) * (1/2:ℝ)^r)^2 := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 r]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) he _

theorem third_size (hn : 0 < n) (C : ℝ) (d R j r : ℕ) :
    size C d R n j (3+r) = C^(j+3) * ((d+R:ℕ):ℝ) *
      (((j+3+r:ℕ):ℝ) * scale d R n (j+3+r)) * (C * scale d R n (j+3+r))^r := by
  rw [show 3+r = 2+(1+r) by omega, size_shift hn,
    show j+2+(1+r) = j+3+r by omega, pow_add _ 1 r, pow_one]
  rw [show j+3 = (j+2)+1 by omega, pow_succ C (j+2)]
  ring

theorem size_tail (hC : 1 ≤ C) (hn : 0 < n) (hp : 3 ≤ p)
    (hr : C * scale d R n (j+p) ≤ 1/4) :
    size C d R n j p ≤ remainder C d R j * scale d R n 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [← Nat.add_assoc] at hr
  have hc : 0 < C := by linarith
  have hh := scale_nonneg d R n (j+3+r)
  have he := weighted_sq (j+3) r (by omega) (mul_nonneg hc.le hh) hr
  have h₁ := scale_nonneg d R n 1
  rw [third_size hn, remainder]
  calc
    _ ≤ C^(j+3) * ((d+R:ℕ):ℝ) *
      (((j+3+r:ℕ):ℝ) * (((j+3+r:ℕ):ℝ) * scale d R n 1)) *
        (C * scale d R n (j+3+r))^r := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (scale_linear _ _ _ _) (by positivity)) (by positivity))
        (by positivity)
    _ = C^(j+3) * ((d+R:ℕ):ℝ) *
      (((j+3+r:ℕ):ℝ)^2 * (C * scale d R n (j+3+r))^r) * scale d R n 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) h₁

end

end SteinerMatchings.Scalar
