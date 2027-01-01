module

public import BlockLaws.Outer.Statement
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# An integral choice of the number of resampled rows

With x = n^(1/160), every exponent of the independent estimate is at
least twice the exponent retained after imposing the two margins.
-/

namespace BlockLaws.Outer

open Real

noncomputable section

def rows (x : ℝ) : ℕ := ⌊x^52⌋₊

def rate (a C : ℝ) : ℝ := a / (64 * C^2)

variable {a C K x u : ℝ} {l : ℕ}

theorem rows_one (hx : 1 ≤ x) : 1 ≤ rows x :=
  (Nat.one_le_floor_iff _).mpr (one_le_pow₀ hx)

theorem rows_le (x : ℝ) : (rows x : ℝ) ≤ x^52 :=
  Nat.floor_le (by positivity)

theorem rows_lower (hx : 1 ≤ x) : x^52 / 2 ≤ (rows x : ℝ) := by
  have he : x^52 < (rows x : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn : (1:ℝ) ≤ rows x := by exact_mod_cast rows_one hx
  linarith

theorem rows_fit (hx : 1 ≤ x) (hK : 0 < K) (hk : K ≤ x) :
    K * rows x ≤ x^160 := by
  calc
    _ ≤ x * x^52 := mul_le_mul hk (rows_le x) (Nat.cast_nonneg _) (by linarith)
    _ = x^53 := by ring
    _ ≤ x^160 := pow_le_pow_right₀ hx (by decide)

theorem rate_pos (ha : 0 < a) (hC : 1 ≤ C) : 0 < rate a C := by
  unfold rate
  positivity

theorem rate_upper (ha : 0 < a) (hC : 1 ≤ C) : 2 * rate a C ≤ a / 2 := by
  have hh : 1 ≤ C^2 := one_le_pow₀ hC
  unfold rate
  calc
    _ ≤ 2 * (a / 4) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith)
    _ = _ := by ring

theorem first_power (ha : 0 < a) (hC : 1 ≤ C) (hx : 1 ≤ x)
    (hl : x^52 / 2 ≤ l) :
    2 * rate a C * x^14 ≤ a * l / (x^4)^4 := by
  have hx' : 0 < x := by linarith
  calc
    _ ≤ a / 2 * x^36 :=
      mul_le_mul (rate_upper ha hC) (pow_le_pow_right₀ hx (by decide))
        (by positivity) (by positivity)
    _ = a * (x^52 / 2) / (x^4)^4 := by field_simp
    _ ≤ _ := by gcongr

theorem second_power (ha : 0 < a) (hC : 1 ≤ C) (hx : 1 ≤ x)
    (hl : 1 ≤ l) (hl' : (l:ℝ) ≤ x^52) :
    2 * rate a C * x^14 ≤ a * x^160 / ((l:ℝ)^2 * (x^4)^8) := by
  have hx' : 0 < x := by linarith
  have hr : 2 * rate a C ≤ a := by linarith [rate_upper ha hC]
  calc
    _ ≤ a * x^24 :=
      mul_le_mul hr (pow_le_pow_right₀ hx (by decide)) (by positivity) ha.le
    _ = a * x^160 / ((x^52)^2 * (x^4)^8) := by field_simp
    _ ≤ _ := by gcongr

theorem third_power (ha : 0 < a) (hC : 1 ≤ C) (hx : 1 ≤ x)
    (hl : x^52 / 2 ≤ l) (hu : 1 / (4 * C * x^80 * x^7) ≤ u) :
    2 * rate a C * x^14 ≤ a * x^160 * min 1 ((l:ℝ)*u^2) / (x^4)^6 := by
  have hx' : 0 < x := by linarith
  have hC' : 0 < C := by linarith
  rcases le_total 1 ((l:ℝ)*u^2) with h | h
  · rw [min_eq_left h,mul_one]
    have hr : 2 * rate a C ≤ a := by linarith [rate_upper ha hC]
    calc
      _ ≤ a * x^136 :=
        mul_le_mul hr (pow_le_pow_right₀ hx (by decide)) (by positivity) ha.le
      _ = a * x^160 / (x^4)^6 := by field_simp
  · rw [min_eq_right h]
    calc
      _ = a * x^160 * ((x^52/2) * (1/(4*C*x^80*x^7))^2) / (x^4)^6 := by
        unfold rate
        field_simp
        ring
      _ ≤ _ := by gcongr

/-- All three exponentials are controlled by a common term. -/
theorem sum_bound (ha : 0 < a) (hC : 1 ≤ C) (hx : 1 ≤ x)
    (hu : 1 / (4 * C * x^80 * x^7) ≤ u) :
    exp (-a * rows x / (x^4)^4) +
      exp (-a * x^160 / ((rows x:ℝ)^2 * (x^4)^8)) +
      exp (-a * x^160 * min 1 ((rows x:ℝ)*u^2) / (x^4)^6) ≤
        3 * exp (-(2 * rate a C * x^14)) := by
  have h₁ := first_power ha hC hx (rows_lower hx)
  have h₂ := second_power ha hC hx (rows_one hx) (rows_le x)
  have h₃ := third_power ha hC hx (rows_lower hx) hu
  simp only [neg_mul, neg_div]
  exact (add_le_add (add_le_add (exp_le_exp.mpr (neg_le_neg h₁))
    (exp_le_exp.mpr (neg_le_neg h₂))) (exp_le_exp.mpr (neg_le_neg h₃))).trans_eq (by ring)

end
end BlockLaws.Outer
