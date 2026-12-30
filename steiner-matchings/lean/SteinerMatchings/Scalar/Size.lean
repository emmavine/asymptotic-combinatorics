module

public import SteinerMatchings.Scalar.Reduction

@[expose] public section

/-! Exact cancellation of the order and a geometric envelope in the pair index. -/

namespace SteinerMatchings.Scalar

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

variable {d R j n p M : ℕ} {C α t b τ H β K e : ℝ}

theorem factor_one (hd : 4 ≤ d) (hC : 1 ≤ C) (R : ℕ) : 1 ≤ factor C d R := by
  have hh : (1:ℝ) ≤ ((d+R:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ d+R by omega)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC)) hh

theorem dyadic (q r : ℕ) (hq : 1 ≤ q) :
    ((q+r:ℕ):ℝ) ≤ (q:ℝ) * 2^r := by
  have hr : r+1 ≤ 2^r := Nat.lt_two_pow_self
  exact_mod_cast (show q+r ≤ q * 2^r from calc
    _ ≤ q * (r+1) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left q hr)

theorem weighted (q r : ℕ) (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    ((q+r:ℕ):ℝ) * x^r ≤ q := by
  calc
    _ ≤ (q:ℝ) * 2^r * (1/2:ℝ)^r := mul_le_mul (dyadic q r hq)
      (pow_le_pow_left₀ hx hu _) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

theorem size_shift (hn : 0 < n) (C : ℝ) (d R j r : ℕ) :
    size C d R n j (2+r) = C^(j+2) * ((d+R:ℕ):ℝ) *
      (((j+2+r:ℕ):ℝ) * (C * scale d R n (j+2+r))^r) := by
  have hp : 2+r ≠ 0 := by omega
  rw [size, units, if_neg hp, ← Nat.add_assoc, pow_add _ (j+2) r, pow_add _ 2 r, mul_pow]
  have he := scale_square hn d R (j+2+r)
  calc
    _ = C^(j+2) * ((n:ℝ) * scale d R n (j+2+r)^2) * (C^r * scale d R n (j+2+r)^r) := by ring
    _ = _ := by rw [he]; ring

theorem size_geometric (hd : 4 ≤ d) (hC : 1 ≤ C) (hn : 0 < n)
    (hp : p = 0 ∨ 2 ≤ p) (hr : C * scale d R n (j+p) ≤ 1/4) :
    size C d R n j p ≤ envelope C d R j := by
  have hc : 0 < C := by linarith
  rcases hp with rfl | hp
  · simp only [size, units, if_true, Nat.add_zero, pow_zero, one_mul, mul_one, envelope]
    exact (pow_le_pow_left₀ hc.le (by linarith : C ≤ 2*C) j).trans
      (le_mul_of_one_le_left (by positivity) (factor_one hd hC R))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [size_shift hn]
  rw [← Nat.add_assoc] at hr
  have hb := weighted (j+2) r (by omega)
    (mul_nonneg hc.le (scale_nonneg d R n (j+2+r))) (by linarith)
  have he : ((j+2:ℕ):ℝ) ≤ 2 * 2^j := by simpa [Nat.add_comm] using dyadic 2 j (by decide)
  apply (mul_le_mul_of_nonneg_left (hb.trans he)
    (by positivity : 0 ≤ C^(j+2) * ((d+R:ℕ):ℝ))).trans_eq
  rw [envelope, factor, mul_pow, pow_add]
  ring

end

end SteinerMatchings.Scalar
