module

public import RuskeySavage.Statements.CircuitsAndSquares

@[expose] public section

/-!
# Numerical thresholds for the lemma on distant squares

With `D = 10 H + 100`, `χ = n^{-D}`, balls of size at most `b = 3 (8n + 9)^(2H + 4)`, test weights at most
`m = 4 n^{-5D-200}` with sum at most `n^4`, tolerance `z = χ/5`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Filter Topology

/-- Powers are eventually below `2^n`. -/
lemma rpow_le_two_pow (r : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (n : ℝ) ^ r ≤ 2 ^ n := by
  have h1 := (isLittleO_rpow_exp_pos_mul_atTop r (Real.log_pos one_lt_two)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (h1.bound one_pos)
  refine ⟨n₀, fun n hn => ?_⟩
  have h2 := h n hn
  simp only [Function.comp, one_mul, Real.norm_eq_abs, Real.abs_exp] at h2
  refine (le_abs_self _).trans (h2.trans (le_of_eq ?_))
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]

/-- The size of the balls. -/
def bb (H n : ℕ) : ℕ := 3 * (8 * n + 9) ^ (2 * H + 4)

lemma cand_num (H k t D E : ℕ) (C : ℝ) (hD : D = 10 * H + 100) (hE : E = 50 * H + 700) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 50 ≤ n ∧ 8 * n + 9 ≤ n ^ 2 ∧
    (bb H n : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ D)⁻¹) ≤ 1 / 10 ∧
    (∀ l : ℝ, (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ l → 1 / l ≤ 4 * ((n : ℝ) ^ E)⁻¹) ∧
    (∀ K : ℝ, K ≤ 2 * k * 2 ^ n * (6 * (t + 1) ^ 2 + 2) →
      K * (2 * Real.exp (-2 * (((n : ℝ) ^ D)⁻¹ / 5) ^ 2 /
        ((bb H n : ℝ) ^ 2 * (4 * ((n : ℝ) ^ E)⁻¹) * (n : ℝ) ^ 4))) < 1) ∧
    3 * (8 * (n : ℝ) + 9) ^ 2 + 6 * k ≤ (n : ℝ) ^ 4 ∧
    2 * ((n : ℝ) ^ 16)⁻¹ * (8 * (n : ℝ) + 9) ^ 2 ≤ 1 / 2 := by
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = 20 * H + 200 := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ := rpow_le_two_pow (C + (E : ℕ))
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = 4 * k * (6 * (t + 1) ^ 2 + 2) := ⟨_, rfl⟩
  refine ⟨n₁ + K₀ + 6 * k + 50, fun n hn => ?_⟩
  have h50 : 50 ≤ n := by omega
  have hx : (50 : ℝ) ≤ n := by exact_mod_cast h50
  have hK : (K₀ : ℝ) ≤ n := by exact_mod_cast (by omega : K₀ ≤ n)
  have hk : 6 * (k : ℝ) ≤ n := by exact_mod_cast (by omega : 6 * k ≤ n)
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = n := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hxd]; linarith
  have hx1 : 1 ≤ x := by rw [hxd]; linarith
  have h89 : 8 * n + 9 ≤ n ^ 2 := by nlinarith
  -- size of the balls
  have hb : (bb H n : ℝ) ≤ x ^ (4 * H + 9) := by
    have h1 : bb H n ≤ n ^ (4 * H + 9) := by
      calc bb H n ≤ n * (n ^ 2) ^ (2 * H + 4) := by
            unfold bb; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h89 _)
        _ = n ^ (4 * H + 9) := by rw [← pow_mul, ← pow_succ']; congr 1; ring
    rw [hxd]; exact_mod_cast h1
  have hb0 : (0 : ℝ) < bb H n := by
    have : 0 < bb H n := by unfold bb; positivity
    exact_mod_cast this
  have hpow : ∀ i : ℕ, 0 < x ^ i := fun i => pow_pos hx0 i
  have h89r : 8 * x + 9 ≤ x ^ 2 := by rw [hxd]; exact_mod_cast h89
  rw [← hxd]
  refine ⟨h50, h89, ?_, fun l hl => ?_, fun K hKle => ?_, ?_, ?_⟩
  · calc (bb H n : ℝ) * (x ^ 2 * (x ^ (D))⁻¹) ≤ x ^ (4 * H + 9) * (x ^ 2 * (x ^ (D))⁻¹) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = x ^ (4 * H + 11) / x ^ (D) := by rw [← mul_assoc, ← pow_add, div_eq_mul_inv]
      _ ≤ 1 / 10 := by
          rw [div_le_div_iff₀ (hpow _) (by norm_num)]
          have h1 : x ^ (4 * H + 11) * x ≤ x ^ (D) := by
            rw [← pow_succ]; exact pow_le_pow_right₀ hx1 (by omega)
          have h2 : x ^ (4 * H + 11) * 10 ≤ x ^ (4 * H + 11) * x :=
            mul_le_mul_of_nonneg_left (by rw [hxd]; linarith) (hpow _).le
          linarith
  · have h1 := hn₁ n (by omega)
    rw [← hxd, Real.rpow_add hx0, Real.rpow_natCast] at h1
    have h2 : 0 < x ^ C := Real.rpow_pos_of_pos hx0 _
    rw [Real.rpow_neg hx0.le] at hl
    have h3 : x ^ (E) ≤ l := by
      refine le_trans ?_ hl
      rw [← div_eq_mul_inv, le_div_iff₀ h2, mul_comm]; exact h1
    have h4 : 0 < l := (hpow _).trans_le h3
    calc 1 / l ≤ 1 / x ^ (E) := one_div_le_one_div_of_le (hpow _) h3
      _ ≤ _ := by rw [one_div]; have := inv_pos.2 (hpow (E)); linarith
  · -- the exponent is at least `n²`
    have hS0 : 0 < (bb H n : ℝ) ^ 2 * (4 * (x ^ (E))⁻¹) * x ^ 4 := by
      have := hpow (E); positivity
    have h1 : -2 * ((x ^ (D))⁻¹ / 5) ^ 2 /
        ((bb H n : ℝ) ^ 2 * (4 * (x ^ (E))⁻¹) * x ^ 4) ≤ -(x ^ 2) := by
      rw [div_le_iff₀ hS0]
      have h2 : (bb H n : ℝ) ^ 2 ≤ x ^ (8 * H + 18) := by
        calc (bb H n : ℝ) ^ 2 ≤ (x ^ (4 * H + 9)) ^ 2 := pow_le_pow_left₀ hb0.le hb 2
          _ = _ := by rw [← pow_mul]; congr 1; ring
      have h3 : x ^ 2 * ((bb H n : ℝ) ^ 2 * (4 * (x ^ (E))⁻¹) * x ^ 4) ≤
          4 * x ^ (8 * H + 24) / x ^ (E) := by
        calc x ^ 2 * ((bb H n : ℝ) ^ 2 * (4 * (x ^ (E))⁻¹) * x ^ 4)
            ≤ x ^ 2 * (x ^ (8 * H + 18) * (4 * (x ^ (E))⁻¹) * x ^ 4) := by
              have := hpow (E); gcongr
          _ = 4 * (x ^ 2 * x ^ (8 * H + 18) * x ^ 4) / x ^ (E) := by
              rw [div_eq_mul_inv]; ring
          _ = _ := by rw [← pow_add, ← pow_add]; congr 3; ring
      have h4 : 4 * x ^ (8 * H + 24) / x ^ (E) ≤ 2 * ((x ^ (D))⁻¹ / 5) ^ 2 := by
        have e1 : 2 * ((x ^ (D))⁻¹ / 5) ^ 2 = 2 / (25 * x ^ (D2)) := by
          have h5 : x ^ (D2) = (x ^ (D)) ^ 2 := by rw [← pow_mul]; congr 1; omega
          have h6 := (hpow (D)).ne'
          rw [h5]; field_simp; norm_num
        rw [e1, div_le_div_iff₀ (hpow _) (by have := hpow (D2); positivity)]
        have h5 : x ^ (8 * H + 24) * x ^ (D2) * x ≤ x ^ (E) := by
          rw [← pow_add, ← pow_succ]; exact pow_le_pow_right₀ hx1 (by omega)
        have h6 : 0 < x ^ (8 * H + 24) * x ^ (D2) := mul_pos (hpow _) (hpow _)
        have h7 : x ^ (8 * H + 24) * x ^ (D2) * 50 ≤ x ^ (8 * H + 24) * x ^ (D2) * x :=
          mul_le_mul_of_nonneg_left (by rw [hxd]; exact hx) h6.le
        linarith
      linarith
    have h2 : K * (2 * Real.exp (-(x ^ 2))) < 1 := by
      have e1 : (2 : ℝ) ^ n ≤ Real.exp x := by
        rw [hxd, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (1 : ℝ); linarith) n
      have e2 : 2 * K ≤ x * Real.exp x := by
        have e3 : 2 * (2 * (k : ℝ) * 2 ^ n * (6 * (t + 1) ^ 2 + 2)) = K₀ * 2 ^ n := by
          rw [hK₀]; push_cast; ring
        calc 2 * K ≤ K₀ * 2 ^ n := by linarith
          _ ≤ x * Real.exp x := mul_le_mul (by rw [hxd]; exact hK) e1 (by positivity) hx0.le
      have e3 : x < Real.exp x := by have := Real.add_one_le_exp x; linarith
      have e4 : x * Real.exp x < Real.exp (x ^ 2) := by
        calc x * Real.exp x < Real.exp x * Real.exp x := mul_lt_mul_of_pos_right e3 (Real.exp_pos x)
          _ = Real.exp (x + x) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (x ^ 2) := Real.exp_le_exp.2 (by nlinarith [show (50 : ℝ) ≤ x by rw [hxd]; exact hx])
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      linarith
    by_cases hK0 : 0 ≤ K
    · refine lt_of_le_of_lt ?_ h2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (by norm_num)) hK0
    · refine lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) one_pos
  · have h1 : (8 * x + 9) ^ 2 ≤ (9 * x) ^ 2 := pow_le_pow_left₀ (by linarith)
      (by rw [hxd]; linarith) 2
    have h2 : (2500 : ℝ) ≤ x ^ 2 := by rw [hxd]; nlinarith
    have h3 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    rw [hxd] at *
    nlinarith
  · have h1 : (8 * x + 9) ^ 2 ≤ (x ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h89r 2
    have h2 : 2 * (x ^ 16)⁻¹ * (8 * x + 9) ^ 2 ≤ 2 * (x ^ 16)⁻¹ * (x ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by have := hpow 16; positivity)
    refine h2.trans ?_
    have h3 : 2 * (x ^ 16)⁻¹ * (x ^ 2) ^ 2 = 2 / x ^ 12 := by
      have := hx0.ne'; field_simp
    rw [h3, div_le_div_iff₀ (hpow _) (by norm_num)]
    have h4 : x ≤ x ^ 12 := le_self_pow₀ hx1 (by norm_num)
    have h5 : (50 : ℝ) ≤ x := by rw [hxd]; exact hx
    linarith

end Combined.Skel
