module

public import SpectralFactors.Nibble.Scale

@[expose] public section

/-! Numerical bounds for the local lemma and the exponential tails. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

variable {d D : ℕ} {a z : ℝ}

namespace Scale

variable (q : Scale d D a)

include q

lemma ticket_nn : 0 ≤ ticket a := by
  have := q.pos
  unfold ticket
  positivity

lemma ticket_small : ticket a ≤ 1 / 2 := by
  unfold ticket
  linarith [q.pow_small (i := 516) (by decide)]

lemma load_nn : 0 ≤ load a := by
  have := q.pos
  unfold load
  positivity

lemma ticket_load : ticket a * ((21 * d : ℕ) : ℝ) ≤ load a := by
  unfold ticket load
  push_cast
  calc
    _ = 168 * a ^ 316 * (a ^ 200 * d) := by ring
    _ ≤ _ := by rw [q.unit]; linarith [pow_pos q.pos 316]

lemma cost_total : 2 * load a * D ≤ 400 * a ^ 116 := by
  calc
    _ ≤ 2 * load a * d := mul_le_mul_of_nonneg_left q.D_le (by have := q.load_nn; positivity)
    _ = 400 * a ^ 116 * (a ^ 200 * d) := by unfold load; ring
    _ = _ := by rw [q.unit, mul_one]

lemma pair_rule (hz : a ≤ z) {n : ℕ} (hn : n ≤ 2) :
    (rate D a z) ^ 2 ≤ ticket a * exp (-(2 * load a * n)) := by
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have hs : load a ≤ 1 / 8 := by
    unfold load
    linarith [q.pow_small (i := 316) (by decide)]
  have he : (1:ℝ) / 2 ≤ exp (-(2 * load a * n)) := by
    have := mul_le_mul hs hn' (Nat.cast_nonneg n) (by norm_num)
    linarith [Real.add_one_le_exp (-(2 * load a * n))]
  calc
    _ ≤ (2 * a ^ 258) ^ 2 := by gcongr; exact (q.rate_pos hz).le; exact q.rate_le hz
    _ = ticket a * (1 / 2) := by unfold ticket; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he q.ticket_nn

lemma test_cost {n : ℕ} (hn : n ≤ 2 * d ^ 2) :
    2 * load a * n ≤ a ^ 104 * d / 4 := by
  have hn' : (n : ℝ) ≤ 2 * d ^ 2 := by exact_mod_cast hn
  calc
    _ ≤ 2 * load a * (2 * d ^ 2) := mul_le_mul_of_nonneg_left hn'
      (by have := q.load_nn; positivity)
    _ = 800 * a ^ 12 * (a ^ 104 * d) * (a ^ 200 * d) := by unfold load; ring
    _ ≤ _ := by
      rw [q.unit, mul_one]
      have h := q.pow_small (i := 12) (by decide)
      have hs : 0 ≤ a ^ 104 * d := mul_nonneg (pow_pos q.pos _).le (by positivity)
      linarith [mul_le_mul_of_nonneg_right h hs]

lemma test_exponent (hz : a ≤ z) {n : ℕ} (hn : n ≤ 2 * d ^ 2) :
    n * (9 * rate D a z * (a ^ 24) ^ 2) - a ^ 24 * tol d a ≤
      -(3 * (a ^ 104 * d) / 4) := by
  have hn' : (n : ℝ) ≤ 2 * d ^ 2 := by exact_mod_cast hn
  have hs : 0 ≤ a ^ 104 * d := mul_nonneg (pow_pos q.pos _).le (by positivity)
  have he : n * (9 * rate D a z * (a ^ 24) ^ 2) ≤ a ^ 104 * d / 4 := by
    have hr := q.rate_pos hz
    calc
      _ ≤ (2 * d ^ 2) * (9 * (2 * a ^ 258) * (a ^ 24) ^ 2) := by
        gcongr
        exact q.rate_le hz
      _ = 36 * a ^ 2 * (a ^ 104 * d) * (a ^ 200 * d) := by ring
      _ ≤ _ := by
        rw [q.unit, mul_one]
        linarith [mul_le_mul_of_nonneg_right (q.pow_small (i := 2) (by decide)) hs]
  unfold tol
  linarith

lemma exponential_ticket :
    2 * exp (-(a ^ 104 * d / 2)) ≤ ticket a := by
  have ha := q.pos
  have hh : exp (-(a ^ 104 * d / 12)) ≤ a ^ 90 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    calc
      (1 : ℝ) = a ^ 90 * (a ^ 104 * d * a ^ 6) := by
        rw [← q.unit]
        ring
      _ ≤ a ^ 90 * (a ^ 104 * d / 12) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (q.pow_small (by decide)).trans (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (a ^ 104 * d / 12)]) (by positivity)
  have he : exp (-(a ^ 104 * d / 2)) ≤ a ^ 516 := by
    calc
      _ = exp (-(a ^ 104 * d / 12)) ^ 6 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      _ ≤ (a ^ 90) ^ 6 := by gcongr
      _ ≤ a ^ 516 := by rw [← pow_mul]; exact q.pow_le (by decide)
  unfold ticket
  linarith [pow_pos ha 516]

lemma test_rule (hz : a ≤ z) {n : ℕ} (hn : n ≤ 2 * d ^ 2) :
    2 * exp (n * (9 * rate D a z * (a ^ 24) ^ 2) - a ^ 24 * tol d a) ≤
      ticket a * exp (-(2 * load a * n)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right q.exponential_ticket (exp_pos _).le)
  rw [mul_assoc (2 : ℝ) (exp _) (exp _), ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith [q.test_exponent hz hn, q.test_cost hn])) (by norm_num)

end Scale

end

end SpectralFactors.Nibble
