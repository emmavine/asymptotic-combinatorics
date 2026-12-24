module

public import MultiIndex.Exponent

/-!
# The constant `18`

For `k = 3, 4` : stages `1 → 1/4 → 1/12`, then ratio `1/3`. For `k ≥ 5` : `ρ₁ = 2 e^{-(k-2)}`, then
ratio `1/4`. Only a few logarithms of rational numbers are needed.
-/

@[expose] public section

open Finset

namespace MultiIndex

/-! ## Values of `g` -/

lemma l_third : gg (1 / 3) = 1 + 2 * (Real.log 2 - Real.log 3) := by
  unfold gg
  rw [show (1:ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  field_simp

lemma l_sixth : gg (1 / 6) = 1 + 5 * (Real.log 5 - Real.log 2 - Real.log 3) := by
  unfold gg
  rw [show (1:ℝ) - 1 / 6 = 5 / (2 * 3) by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  field_simp; ring

lemma l_quarter : gg (1 / 4) = 1 + 3 * (Real.log 3 - 2 * Real.log 2) := by
  unfold gg
  rw [show (1:ℝ) - 1 / 4 = 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; field_simp; ring

lemma l_eighth : gg (1 / 8) = 1 + 7 * (Real.log 7 - 3 * Real.log 2) := by
  unfold gg
  rw [show (1:ℝ) - 1 / 8 = 7 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; field_simp; ring

lemma l_twelfth : gg (1 / 12) = 1 + 11 * (Real.log 11 - 2 * Real.log 2 - Real.log 3) := by
  unfold gg
  rw [show (1:ℝ) - 1 / 12 = 11 / (2 ^ 2 * 3) by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast; field_simp; ring

lemma l_36 : gg (1 / 36) = 1 + 35 * (Real.log 5 + Real.log 7 - 2 * Real.log 2 - 2 * Real.log 3) := by
  unfold gg
  rw [show (1:ℝ) - 1 / 36 = (5 * 7) / (2 ^ 2 * 3 ^ 2) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast; field_simp; ring

/-! ## The exponentials for `k = 3, 4` -/

/-- `Lam 3 1 (1/4)`. -/
lemma Lam_first (k : ℕ) : Lam k 1 (1 / 4) = 1 + Real.log (2 ^ 16 * 3 ^ 3 / 7 ^ 7)
    + (k - 3) * gg (1 / 4) := by
  unfold Lam
  rw [show (1:ℝ) / 4 / 1 = 1 / 4 by norm_num, show (1:ℝ) / 4 / (2 * 1) = 1 / 8 by norm_num,
    l_quarter, l_eighth, Real.log_one, show Real.log (1 / 4) = -(2 * Real.log 2) by
      rw [one_div, Real.log_inv, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

lemma Lam_second (k : ℕ) : Lam k (1 / 4) (1 / 12) =
    1 + Real.log (11 ^ 22 / (2 ^ 44 * 3 ^ 14 * 5 ^ 5)) + (k - 3) * gg (1 / 12) := by
  unfold Lam
  rw [show (1:ℝ) / 12 / (1 / 4) = 1 / 3 by norm_num, show (1:ℝ) / 12 / (2 * (1 / 4)) = 1 / 6 by
    norm_num, l_third, l_sixth, l_twelfth, show Real.log (1 / 4) = -(2 * Real.log 2) by
      rw [one_div, Real.log_inv, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring,
    show Real.log (1 / 12) = -(2 * Real.log 2) - Real.log 3 by
      rw [one_div, Real.log_inv, show (12:ℝ) = 2 ^ 2 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

lemma geom_exponent (k : ℕ) : 1 - Real.log 2 - Real.log (1 / 3) - gg (1 / 3) - gg (1 / 3 / 2)
    + (k - 1) * gg (1 / 3 * (1 / 12)) =
    1 + Real.log (5 ^ 65 * 7 ^ 70 / (2 ^ 138 * 3 ^ 132)) + (k - 3) * gg (1 / 36) := by
  rw [show (1:ℝ) / 3 / 2 = 1 / 6 by norm_num, show (1:ℝ) / 3 * (1 / 12) = 1 / 36 by norm_num,
    l_third, l_sixth, l_36, one_div, Real.log_inv,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

lemma exp_half_le {m : ℕ} {A c : ℝ} (hA : 0 < A) (hc : 0 ≤ c) (h : A ≤ c ^ 2) :
    Real.exp ((m + Real.log A) / 2) ≤ Real.exp (m / 2) * c := by
  rw [add_div, Real.exp_add, Real.exp_half (Real.log A), Real.exp_log hA]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨hc, h⟩) (Real.exp_pos _).le

lemma sqrt_twelfth : √(1 / 12 : ℝ) ≤ 0.2886752 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

lemma sqrt_third : √(1 / 3 : ℝ) ≤ 0.5773503 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

lemma numeric_three : ∃ ρ₁ ρ₂ q : ℝ, 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < 1 ∧
    0 < q ∧ q < 1 ∧ (((3 : ℕ) : ℝ) - 1) * ρ₁ ≤ 1 ∧
    (Real.exp (max (((3 : ℕ) : ℝ) - 2) (Lam 3 1 ρ₁) / 2) + Real.exp (Lam 3 ρ₁ ρ₂ / 2)
      + geom 3 ρ₂ q) ^ 2 < Real.exp (((3 : ℕ) : ℝ) - 2) + 18 := by
  refine ⟨1 / 4, 1 / 12, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  have h1 : Lam 3 1 (1 / 4) = (1 : ℕ) + Real.log (2 ^ 16 * 3 ^ 3 / 7 ^ 7) := by
    rw [Lam_first]; push_cast; ring
  have h2 : Lam 3 (1 / 4) (1 / 12) = (1 : ℕ) + Real.log (11 ^ 22 / (2 ^ 44 * 3 ^ 14 * 5 ^ 5)) := by
    rw [Lam_second]; push_cast; ring
  have hmax : max (((3 : ℕ) : ℝ) - 2) (Lam 3 1 (1 / 4)) = Lam 3 1 (1 / 4) := by
    refine max_eq_right ?_
    rw [h1]
    have : 0 ≤ Real.log (2 ^ 16 * 3 ^ 3 / 7 ^ 7) := Real.log_nonneg (by norm_num)
    push_cast; linarith
  have b1 : Real.exp (Lam 3 1 (1 / 4) / 2) ≤ Real.exp ((1 : ℕ) / 2) * 1.465814 := by
    rw [h1]; exact exp_half_le (by norm_num) (by norm_num) (by norm_num)
  have b2 : Real.exp (Lam 3 (1 / 4) (1 / 12) / 2) ≤ Real.exp ((1 : ℕ) / 2) * 0.556399 := by
    rw [h2]; exact exp_half_le (by norm_num) (by norm_num) (by norm_num)
  have b3 : geom 3 (1 / 12) (1 / 3) ≤ Real.exp ((1 : ℕ) / 2) * 0.738447 := by
    unfold geom
    rw [geom_exponent, show (1:ℝ) + Real.log (5 ^ 65 * 7 ^ 70 / (2 ^ 138 * 3 ^ 132))
      + (((3 : ℕ) : ℝ) - 3) * gg (1 / 36)
      = (1 : ℕ) + Real.log (5 ^ 65 * 7 ^ 70 / (2 ^ 138 * 3 ^ 132)) by push_cast; ring]
    have h3 := exp_half_le (m := 1) (A := 5 ^ 65 * 7 ^ 70 / (2 ^ 138 * 3 ^ 132)) (c := 1.081146)
      (by norm_num) (by norm_num) (by norm_num)
    have h4 := sqrt_third
    rw [div_le_iff₀ (by linarith)]
    have hE := Real.exp_pos (((1 : ℕ) : ℝ) / 2)
    calc _ ≤ 0.2886752 * (Real.exp ((1 : ℕ) / 2) * 1.081146) :=
          mul_le_mul sqrt_twelfth h3 (Real.exp_pos _).le (by norm_num)
      _ ≤ Real.exp ((1 : ℕ) / 2) * 0.738447 * (1 - 0.5773503) := by
          nlinarith
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [hmax]
  have hsum := add_le_add (add_le_add b1 b2) b3
  have hsq : Real.exp (((1 : ℕ) : ℝ) / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hg0 : 0 ≤ geom 3 (1 / 12) (1 / 3) := by
    unfold geom
    exact div_nonneg (by positivity) (by linarith [sqrt_third])
  refine (pow_le_pow_left₀ (by positivity) hsum 2).trans_lt ?_
  rw [show Real.exp (((1 : ℕ) : ℝ) / 2) * 1.465814 + Real.exp (((1 : ℕ) : ℝ) / 2) * 0.556399
    + Real.exp (((1 : ℕ) : ℝ) / 2) * 0.738447 = Real.exp (((1 : ℕ) : ℝ) / 2) * 2.76066 by ring,
    mul_pow, hsq, show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num]
  have := Real.exp_one_lt_d9
  norm_num
  linarith

lemma numeric_four : ∃ ρ₁ ρ₂ q : ℝ, 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < 1 ∧
    0 < q ∧ q < 1 ∧ (((4 : ℕ) : ℝ) - 1) * ρ₁ ≤ 1 ∧
    (Real.exp (max (((4 : ℕ) : ℝ) - 2) (Lam 4 1 ρ₁) / 2) + Real.exp (Lam 4 ρ₁ ρ₂ / 2)
      + geom 4 ρ₂ q) ^ 2 < Real.exp (((4 : ℕ) : ℝ) - 2) + 18 := by
  refine ⟨1 / 4, 1 / 12, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  have h1 : Lam 4 1 (1 / 4) = (2 : ℕ) + Real.log (2 ^ 10 * 3 ^ 6 / 7 ^ 7) := by
    rw [Lam_first, l_quarter, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    simp only [Real.log_pow]
    push_cast; ring
  have h2 : Lam 4 (1 / 4) (1 / 12) = (2 : ℕ) + Real.log (11 ^ 33 / (2 ^ 66 * 3 ^ 25 * 5 ^ 5)) := by
    rw [Lam_second, l_twelfth, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    simp only [Real.log_pow]
    push_cast; ring
  have hmax : max (((4 : ℕ) : ℝ) - 2) (Lam 4 1 (1 / 4)) = ((4 : ℕ) : ℝ) - 2 := by
    refine max_eq_left ?_
    rw [h1]
    have : Real.log (2 ^ 10 * 3 ^ 6 / 7 ^ 7) ≤ 0 :=
      Real.log_nonpos (by norm_num) (by norm_num)
    push_cast; linarith
  have b2 : Real.exp (Lam 4 (1 / 4) (1 / 12) / 2) ≤ Real.exp ((2 : ℕ) / 2) * 0.35 := by
    rw [h2]; exact exp_half_le (by norm_num) (by norm_num) (by norm_num)
  have b3 : geom 4 (1 / 12) (1 / 3) ≤ Real.exp ((2 : ℕ) / 2) * 0.5 := by
    unfold geom
    rw [geom_exponent, show (1:ℝ) + Real.log (5 ^ 65 * 7 ^ 70 / (2 ^ 138 * 3 ^ 132))
      + (((4 : ℕ) : ℝ) - 3) * gg (1 / 36)
      = (2 : ℕ) + Real.log (5 ^ 100 * 7 ^ 105 / (2 ^ 208 * 3 ^ 202)) by
        rw [l_36, Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num)]
        simp only [Real.log_pow]
        push_cast; ring]
    have h3 := exp_half_le (m := 2) (A := 5 ^ 100 * 7 ^ 105 / (2 ^ 208 * 3 ^ 202)) (c := 0.7)
      (by norm_num) (by norm_num) (by norm_num)
    have h4 := sqrt_third
    rw [div_le_iff₀ (by linarith)]
    have hE := Real.exp_pos (((2 : ℕ) : ℝ) / 2)
    calc _ ≤ 0.2886752 * (Real.exp ((2 : ℕ) / 2) * 0.7) :=
          mul_le_mul sqrt_twelfth h3 (Real.exp_pos _).le (by norm_num)
      _ ≤ Real.exp ((2 : ℕ) / 2) * 0.5 * (1 - 0.5773503) := by
          nlinarith
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [hmax]
  have e1 : Real.exp ((((4 : ℕ) : ℝ) - 2) / 2) = Real.exp ((2 : ℕ) / 2) := by
    congr 1; norm_num
  rw [e1]
  have hsum := add_le_add (add_le_add (le_refl (Real.exp (((2 : ℕ) : ℝ) / 2))) b2) b3
  have hsq : Real.exp (((2 : ℕ) : ℝ) / 2) = Real.exp 1 := by congr 1; norm_num
  have hsq2 : Real.exp (((4 : ℕ) : ℝ) - 2) = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; norm_num
  have hg0 : 0 ≤ geom 4 (1 / 12) (1 / 3) := by
    unfold geom
    exact div_nonneg (by positivity) (by linarith [sqrt_third])
  refine (pow_le_pow_left₀ (by positivity) hsum 2).trans_lt ?_
  rw [hsq, hsq2]
  have h5 := Real.exp_one_lt_d9
  have h6 := Real.exp_pos 1
  nlinarith

/-! ## The case `k ≥ 5` -/

lemma exp_803 : Real.exp 0.803 ≤ 2.24 := by
  have h1 : Real.exp 0.803 * Real.exp 0.197 = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.197 by norm_num)
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.exp_pos 0.803
  nlinarith

lemma numeric_large {k : ℕ} (hk : 5 ≤ k) : ∃ ρ₁ ρ₂ q : ℝ, 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < 1 ∧
    0 < q ∧ q < 1 ∧ ((k:ℝ) - 1) * ρ₁ ≤ 1 ∧
    (Real.exp (max ((k:ℝ) - 2) (Lam k 1 ρ₁) / 2) + Real.exp (Lam k ρ₁ ρ₂ / 2)
      + geom k ρ₂ q) ^ 2 < Real.exp ((k:ℝ) - 2) + 18 := by
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  set x : ℝ := (k:ℝ) - 2 with hx
  have hx3 : 3 ≤ x := by rw [hx]; linarith
  set ρ : ℝ := 2 * Real.exp (-x) with hρ
  have hρ0 : 0 < ρ := by positivity
  have he3 : (20:ℝ) ≤ Real.exp 3 := by
    have h := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h2 : (2.718:ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h2 ⊢; linarith
  -- `x e^{-x} ≤ 3 e^{-3} ≤ 3 / 20`
  have hxe : x * Real.exp (-x) ≤ 3 / 20 := by
    have h1 : x / 3 * 20 ≤ Real.exp x := by
      have h2 := Real.add_one_le_exp (x - 3)
      have h3 : Real.exp x = Real.exp (x - 3) * Real.exp 3 := by rw [← Real.exp_add]; congr 1; ring
      rw [h3]
      exact mul_le_mul (by linarith) he3 (by norm_num) (Real.exp_pos _).le
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have he : Real.exp (-x) ≤ 1 / 20 := by nlinarith [Real.exp_pos (-x)]
  have hxρ : x * ρ ≤ 3 / 10 := by rw [hρ]; linarith
  have hkρ : ((k:ℝ) - 1) * ρ ≤ 2 / 5 := by
    have : (k:ℝ) - 1 = x + 1 := by rw [hx]; ring
    rw [this, hρ]; linarith
  have hρ1 : ρ ≤ 1 / 10 := by rw [hρ]; linarith
  refine ⟨ρ, ρ / 4, 1 / 4, by positivity, by linarith, by linarith, by norm_num, by norm_num,
    by linarith, ?_⟩
  have hlogρ : Real.log ρ = Real.log 2 - x := by
    rw [hρ, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have g1 := gg_le hρ0 (by linarith)
  have g2 := gg_nonneg (x := ρ / 2) (by positivity) (by linarith)
  have g3 := le_gg (x := 1 / 4) (by norm_num) (by norm_num)
  have g4 := le_gg (x := 1 / 8) (by norm_num) (by norm_num)
  have g5 := gg_le (x := ρ / 4) (by positivity) (by linarith)
  have g6 := gg_le (x := 1 / 4 * (ρ / 4)) (by positivity) (by linarith)
  have hk1 : (0:ℝ) ≤ (k:ℝ) - 1 := by linarith
  have hmax : max x (Lam k 1 ρ) = x := by
    refine max_eq_left ?_
    unfold Lam
    rw [Real.log_one, div_one, mul_one, hlogρ, show (k:ℝ) - 1 = x + 1 by rw [hx]; ring]
    have := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ x)
    linarith
  set F : ℝ := Real.exp (x / 2) with hF
  have hF0 : 0 < F := Real.exp_pos _
  have hF2 : F ^ 2 = Real.exp x := by rw [hF, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hF20 : 20 ≤ F ^ 2 := by rw [hF2]; exact he3.trans (Real.exp_le_exp.2 hx3)
  have hsρ : √ρ ≤ 1.41422 / F := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, hF2, hρ, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  have hlog4 : Real.log (ρ / 4) = Real.log ρ - 2 * Real.log 2 := by
    rw [Real.log_div hρ0.ne' (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have b2 : Real.exp (Lam k ρ (ρ / 4) / 2) ≤ √ρ * 2.24 := by
    have h1 : Lam k ρ (ρ / 4) ≤ Real.log ρ + 1.606 := by
      unfold Lam
      rw [show ρ / 4 / ρ = 1 / 4 by field_simp, show ρ / 4 / (2 * ρ) = 1 / 8 by field_simp; norm_num,
        hlog4]
      have := mul_le_mul_of_nonneg_left g5 hk1
      linarith
    calc Real.exp (Lam k ρ (ρ / 4) / 2) ≤ Real.exp (Real.log ρ / 2 + 0.803) :=
          Real.exp_le_exp.2 (by linarith)
      _ = √ρ * Real.exp 0.803 := by rw [Real.exp_add, Real.exp_half, Real.exp_log hρ0]
      _ ≤ √ρ * 2.24 := mul_le_mul_of_nonneg_left exp_803 (Real.sqrt_nonneg _)
  have hs4 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1:ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have b3 : geom k (ρ / 4) (1 / 4) ≤ √ρ * 2.24 := by
    unfold geom
    rw [div_eq_mul_one_div ρ 4, Real.sqrt_mul hρ0.le, hs4, ← div_eq_mul_one_div ρ 4]
    have h1 : (1 - Real.log 2 - Real.log (1 / 4) - gg (1 / 4) - gg (1 / 4 / 2)
        + (k - 1) * gg (1 / 4 * (ρ / 4))) / 2 ≤ 0.803 := by
      rw [show (1:ℝ) / 4 / 2 = 1 / 8 by norm_num, one_div (4:ℝ), Real.log_inv,
        show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      rw [show ((2:ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num, show (2:ℝ) ^ 2 = 4 by norm_num]
      have := mul_le_mul_of_nonneg_left g6 hk1
      push_cast
      linarith
    have h2 := (Real.exp_le_exp.2 h1).trans exp_803
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg ρ)
    refine le_trans (le_of_eq ?_) h3
    field_simp; norm_num
  have hg0 : 0 ≤ geom k (ρ / 4) (1 / 4) := by
    unfold geom
    rw [hs4]
    exact div_nonneg (by positivity) (by norm_num)
  rw [hmax]
  have hs2 : √ρ * 2.24 + √ρ * 2.24 ≤ 6.336 / F := by
    calc √ρ * 2.24 + √ρ * 2.24 = √ρ * 4.48 := by ring
      _ ≤ 1.41422 / F * 4.48 := mul_le_mul_of_nonneg_right hsρ (by norm_num)
      _ = 6.3357056 / F := by ring
      _ ≤ 6.336 / F := div_le_div_of_nonneg_right (by norm_num) hF0.le
  have hsum : F + Real.exp (Lam k ρ (ρ / 4) / 2) + geom k (ρ / 4) (1 / 4) ≤ F + 6.336 / F := by
    linarith
  refine (pow_le_pow_left₀ (by positivity) hsum 2).trans_lt ?_
  rw [← hF2]
  have h1 : (F + 6.336 / F) ^ 2 = F ^ 2 + 12.672 + 6.336 ^ 2 / F ^ 2 := by field_simp; ring
  have h2 : (6.336:ℝ) ^ 2 / F ^ 2 ≤ 6.336 ^ 2 / 20 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hF20
  rw [h1]
  norm_num at h2 ⊢
  linarith

theorem numeric : Numeric 18 := by
  intro k hk
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k
    · exact numeric_three
    · exact numeric_four
  · exact numeric_large h

end MultiIndex
