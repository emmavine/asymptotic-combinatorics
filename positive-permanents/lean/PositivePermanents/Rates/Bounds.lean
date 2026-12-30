module

public import PositivePermanents.Rates.Statement

@[expose] public section

/-! Uniform finite estimates for a binomial endpoint, including both extreme parameters. -/

namespace PositivePermanents.Rates

open Filter Topology

noncomputable section

variable {t x : ℝ} {n : ℕ}

theorem one_step (ht : 0 ≤ t) (hu : t ≤ 1) :
    1-t^2 ≤ (1-t)*Real.exp t ∧ (1-t)*Real.exp t ≤ 1 := by
  constructor
  · have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (sub_nonneg.mpr hu)
    linarith
  have hh : 1-t ≤ Real.exp (-t) := by linarith only [Real.add_one_le_exp (-t)]
  exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

theorem relative_error (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    0 ≤ 1-(1-t)^n * Real.exp (n*t) ∧ 1-(1-t)^n * Real.exp (n*t) ≤ n*t^2 := by
  obtain ⟨hl,hh⟩ := one_step ht hu
  have hz : 0 ≤ (1-t)*Real.exp t := mul_nonneg (sub_nonneg.mpr hu) (Real.exp_pos _).le
  rw [Real.exp_nat_mul,← mul_pow]
  refine ⟨sub_nonneg.mpr (pow_le_one₀ hz hh),?_⟩
  have he := one_add_mul_sub_le_pow ((by norm_num : (-1:ℝ) ≤ 0).trans hz) n
  linarith only [he,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]

theorem decay (hx : 0 ≤ x) : x^2 * Real.exp (-x) ≤ 27/(1+x) := by
  have hh : 1+x ≤ 3 * Real.exp (x/3) := by linarith [Real.add_one_le_exp (x/3)]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x) hh 3
  rw [mul_pow,← Real.exp_nat_mul,show ((3:ℕ):ℝ)*(x/3) = x by push_cast; ring] at he
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith : x ≤ 1+x) 2)
    (by positivity : 0 ≤ 1+x)
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [hp,he]

theorem scaled_error (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    0 ≤ n*(Real.exp (-(n*t)) - (1-t)^n) ∧
    n*(Real.exp (-(n*t)) - (1-t)^n) ≤ 27/(1+n*t) := by
  obtain ⟨hl,hh⟩ := relative_error ht hu n
  have hp : 0 ≤ n*Real.exp (-(n*t)) := by positivity
  have he : n*(Real.exp (-(n*t)) - (1-t)^n) =
      n*Real.exp (-(n*t)) * (1-(1-t)^n * Real.exp (n*t)) := by
    have hc : Real.exp (-(n*t)) * Real.exp (n*t) = 1 := by
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    linear_combination (n:ℝ) * (1-t)^n * hc
  rw [he]
  refine ⟨mul_nonneg hp hl,(mul_le_mul_of_nonneg_left hh hp).trans ?_⟩
  exact le_trans (le_of_eq (by ring)) (decay (show 0 ≤ n*t by positivity))

theorem unscaled_error (hn : 0 < n) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ Real.exp (-(n*t)) - (1-t)^n ∧ Real.exp (-(n*t)) - (1-t)^n ≤ 27/(n:ℝ) := by
  obtain ⟨hl,hh⟩ := scaled_error ht hu n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨nonneg_of_mul_nonneg_right hl hp,?_⟩
  rw [le_div_iff₀ hp,mul_comm]
  exact hh.trans (div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity)))

theorem weighted_error (hn : 0 < n) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ Real.exp (-(n*t-Real.log n)) - n*(1-t)^n ∧
    Real.exp (-(n*t-Real.log n)) - n*(1-t)^n ≤ 27/(1+n*t) := by
  rw [neg_sub,sub_eq_add_neg (Real.log n),Real.exp_add,Real.exp_log (by positivity),← mul_sub]
  exact scaled_error ht hu n

end

end PositivePermanents.Rates
