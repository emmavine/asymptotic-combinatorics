module

public import NearTransversals.MomentProducts
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# One letter of a projected word

We keep the phases inside the scaled complex coordinates. No inverse
of a coordinate is used, including for a singleton at a zero.
-/

namespace NearTransversals.Words

open Polynomial Finset Moments
open scoped ComplexConjugate

noncomputable section

def slope (a : ℂ) (d : ℕ) := (-a)^(d-1) * d

def value (a : ℂ) (d : ℕ) := slope a d + (-a)^d * conj a

def factor (a : ℂ) (d : ℕ) : ℂ[X] := affine (value a d) (slope a d)

def defect (a : ℂ) := |‖a‖^2 - 1|

theorem factor_eq (a : ℂ) (d : ℕ) :
    factor a d = C (slope a d) * X + C ((-a)^d * conj a) := by
  rw [factor, affine, value, map_add]
  ring

@[simp] theorem slope_zero (a : ℂ) : slope a 0 = 0 := by simp [slope]
@[simp] theorem value_zero (a : ℂ) : value a 0 = conj a := by simp [value]
@[simp] theorem factor_zero (a : ℂ) : factor a 0 = C (conj a) := by simp [factor_eq]
@[simp] theorem slope_one (a : ℂ) : slope a 1 = 1 := by simp [slope]

theorem value_one (a : ℂ) : value a 1 = 1 - (‖a‖:ℂ)^2 := by
  rw [value, slope_one, pow_one, neg_mul, Complex.mul_conj', sub_eq_add_neg]

@[simp] theorem factor_one (a : ℂ) : factor a 1 = X - C ((‖a‖:ℂ)^2) := by
  rw [factor_eq, slope_one, pow_one, neg_mul, Complex.mul_conj', map_neg, map_one, one_mul,
    sub_eq_add_neg]

theorem singleton_zero : factor 0 1 = X := by simp

theorem norm_value_one (a : ℂ) : ‖value a 1‖ = defect a := by
  rw [value_one, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, defect]

theorem defect_le {a : ℂ} (ha : ‖a‖ ≤ 2) : defect a ≤ 3 := by
  rw [defect, abs_le]
  constructor <;> nlinarith [norm_nonneg a]

theorem norm_total {a : ℂ} (ha : ‖a‖ ≤ 2) {d : ℕ} (hd : 1 ≤ d) :
    ‖slope a d‖ + ‖value a d‖ ≤ 16^d := by
  have hh : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hs : ‖slope a d‖ ≤ 4^d := by
    rw [slope, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
    calc
      _ ≤ (2:ℝ)^d * 2^d := mul_le_mul
        ((pow_le_pow_left₀ (norm_nonneg _) ha _).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))) hh (by positivity) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have hv : ‖(-a)^d * conj a‖ ≤ 4^d := by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_conj]
    have hu : (2:ℝ) ≤ 2^d := by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hd
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha d) (ha.trans hu) (norm_nonneg _)
      (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
  have he : (3:ℝ) ≤ 4^d := by
    exact (by norm_num : (3:ℝ) ≤ 4^1).trans (pow_le_pow_right₀ (by norm_num) hd)
  rw [value]
  calc
    _ ≤ 3*4^d := by linarith [norm_add_le (slope a d) ((-a)^d * conj a)]
    _ ≤ (4:ℝ)^d*4^d := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

theorem norm_scaled {a : ℂ} (ha : ‖a‖ ≤ 2) {d : ℕ} (hd : 1 ≤ d)
    {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/16) :
    5*β*‖slope a d‖ + ‖value a d‖ ≤
      16^d * (if d = 1 then β + defect a else 1) := by
  split
  · rename_i h
    rw [h, slope_one, norm_one, norm_value_one, pow_one]
    have hp : 0 ≤ defect a := abs_nonneg _
    linarith
  · rw [mul_one]
    exact (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) (by linarith :
      5*β ≤ 1)) _).trans (norm_total ha hd)

@[simp] theorem constant_one : value 1 1 = 0 := by simp [value_one]
@[simp] theorem constant_two : value 1 2 = -1 := by norm_num [value, slope]
@[simp] theorem constant_three : value 1 3 = 2 := by norm_num [value, slope]

end

end NearTransversals.Words
