module

public import GrayFine.Defs

/-!
# The inequalities of one real variable used in § 7
-/

@[expose] public section

open Real

noncomputable section

namespace GrayFine

/-- Relative entropy of two Bernoulli laws. -/
def kl (t q : ℝ) : ℝ := t * log (t / q) + (1 - t) * log ((1 - t) / (1 - q))

lemma mul_log_div (t : ℝ) {q : ℝ} (hq : 0 < q) : t * log (t / q) = t * log t - t * log q := by
  rcases eq_or_ne t 0 with h | h
  · simp [h]
  · rw [log_div h hq.ne']
    ring

lemma hh_eq (t : ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    hh t = -(kl t q) - t * log q - (1 - t) * log (1 - q) := by
  unfold hh kl
  rw [mul_log_div t hq, mul_log_div (1 - t) (sub_pos.mpr hq1)]
  ring

/-- `x log (x / y) ≥ x - y`. -/
lemma sub_le_mul_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp
    linarith
  have h1 := log_le_sub_one_of_pos (div_pos hy h)
  have h2 : log (y / x) = -log (x / y) := by
    rw [← log_inv, inv_div]
  have h3 : x * (y / x - 1) = y - x := by
    field_simp
  have h4 := mul_le_mul_of_nonneg_left h1 h.le
  rw [h2, h3] at h4
  linarith

/-- Convexity of `kl · q`. -/
lemma kl_sub {a u q : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : 0 < u) (hu1 : u < 1) (hq : 0 < q) (hq1 : q < 1) :
    kl u q - kl a q ≤ (u - a) * (log (u / q) - log ((1 - u) / (1 - q))) := by
  have hq' : 0 < 1 - q := sub_pos.mpr hq1
  have hu' : 0 < 1 - u := sub_pos.mpr hu1
  have key : ∀ x y r : ℝ, 0 ≤ x → 0 < y → 0 < r → x * log (y / r) + (x - y) ≤ x * log (x / r) := by
    intro x y r hx hy hr
    have h1 := sub_le_mul_log hx hy
    rw [mul_log_div x hr, mul_log_div x hy] at *
    rw [log_div hy.ne' hr.ne']
    linarith
  have h1 := key a u q ha hu hq
  have h2 := key (1 - a) (1 - u) (1 - q) (by linarith) hu' hq'
  unfold kl
  nlinarith [h1, h2]

lemma kl_self {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : kl q q = 0 := by
  unfold kl
  rw [div_self hq.ne', div_self (sub_pos.mpr hq1).ne', log_one]
  ring

lemma kl_le_sq {t q : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 < q) (hq1 : q < 1) :
    kl t q ≤ (t - q) ^ 2 / (q * (1 - q)) := by
  have hq' : 0 < 1 - q := sub_pos.mpr hq1
  have key : ∀ x r : ℝ, 0 ≤ x → 0 < r → x * log (x / r) ≤ x * (x / r - 1) := by
    intro x r hx hr
    rcases hx.eq_or_lt with h | h
    · rw [← h]
      simp
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h hr)) hx
  have h1 := key t q ht hq
  have h2 := key (1 - t) (1 - q) (by linarith) hq'
  have e : t * (t / q - 1) + (1 - t) * ((1 - t) / (1 - q) - 1) = (t - q) ^ 2 / (q * (1 - q)) := by
    have := hq.ne'
    have := hq'.ne'
    field_simp
    ring
  unfold kl
  linarith

/-- With `q = 2/d`, the entry `1/d` costs `(1 - log 2) / d`. -/
lemma kl_inv {d : ℝ} (hd : 4 ≤ d) : kl (1 / d) (2 / d) ≤ (1 - log 2) / d + 2 / d ^ 2 := by
  have h0 : 0 < d := by linarith
  have h2 : 0 < d - 2 := by linarith
  have h1 : (1 / d) / (2 / d) = (2 : ℝ)⁻¹ := by field_simp
  have e : (1 - 1 / d) / (1 - 2 / d) = 1 + 1 / (d - 2) := by
    have h3 : d - 2 ≠ 0 := h2.ne'
    field_simp
    ring
  have h3 : log (1 + 1 / (d - 2)) ≤ 1 / (d - 2) := by
    have h4 : 0 < 1 + 1 / (d - 2) := by
      have : 0 < 1 / (d - 2) := by positivity
      linarith
    linarith [log_le_sub_one_of_pos h4]
  have h5 : 0 ≤ 1 - 1 / d := by
    have : 1 / d ≤ 1 := by
      rw [div_le_one h0]
      linarith
    linarith
  unfold kl
  rw [h1, log_inv, e]
  have h6 := mul_le_mul_of_nonneg_left h3 h5
  have h7 : (1 - 1 / d) * (1 / (d - 2)) ≤ 1 / d + 2 / d ^ 2 := by
    have e1 : (1 - 1 / d) * (1 / (d - 2)) = (d - 1) / (d * (d - 2)) := by field_simp
    have e2 : 1 / d + 2 / d ^ 2 = (d + 2) / d ^ 2 := by
      field_simp
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e3 : (1 - log 2) / d + 2 / d ^ 2 = 1 / d * (-log 2) + (1 / d + 2 / d ^ 2) := by ring
  rw [e3]
  linarith

/-- `- log (1 - x) ≤ x + x²/2 + x³/(1-x)` and the other side. -/
lemma log_one_sub_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    |x + x ^ 2 / 2 + log (1 - x)| ≤ x ^ 3 / (1 - x) := by
  have h := abs_log_sub_add_sum_range_le (x := x) (by rwa [abs_of_nonneg hx]) 2
  rw [abs_of_nonneg hx] at h
  have e : ∑ i ∈ Finset.range 2, x ^ (i + 1) / ((i : ℝ) + 1) = x + x ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rwa [e] at h

lemma vertexTerm_zero : vertexTerm 0 0 = 0 := by simp [vertexTerm]

lemma vertexTerm_one {D : ℕ} (hD : 2 ≤ D) : -1 ≤ vertexTerm D 1 := by
  have h0 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0 : ℝ) < D := by linarith
  have hx : 0 < 1 - 1 / (D : ℝ) := by
    have : 1 / (D : ℝ) < 1 := by
      rw [div_lt_one hp]
      linarith
    linarith
  have h1 := one_sub_inv_le_log_of_pos hx
  have e : vertexTerm D 1 = ((D : ℝ) - 1) * log (1 - 1 / D) := by
    unfold vertexTerm
    rw [Nat.choose_one_right, Nat.cast_one, one_mul, Nat.cast_sub (by omega), Nat.cast_one, one_div,
      log_inv]
    ring
  have h2 : 1 - (1 - 1 / (D : ℝ))⁻¹ = -(1 / ((D : ℝ) - 1)) := by
    have h3 : (D : ℝ) - 1 ≠ 0 := by linarith
    have h4 : 1 - 1 / (D : ℝ) = ((D : ℝ) - 1) / D := by field_simp
    rw [h4, inv_div]
    field_simp
    ring
  rw [h2] at h1
  have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ D - 1 by linarith)
  have h6 : ((D : ℝ) - 1) * -(1 / ((D : ℝ) - 1)) = -1 := by
    have h3 : (D : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [e]
  linarith

lemma vertexTerm_two {D : ℕ} (hD : 8 ≤ D) : log 2 - 2 + 1 / D - 8 / (D : ℝ) ^ 2 ≤ vertexTerm D 2 := by
  have h0 : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0 : ℝ) < D := by linarith
  set y : ℝ := 1 / D with hy
  have hy0 : 0 ≤ y := by positivity
  have hy8 : y ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h0
  have hchoose : (D.choose 2 : ℝ) = D * (D - 1) / 2 := by
    rw [Nat.cast_choose_two]
  have h1y : 0 < 1 - y := by linarith
  have h2y : 0 < 1 - 2 * y := by linarith
  have e : vertexTerm D 2 = log 2 + log (1 - y) + ((D : ℝ) - 2) * log (1 - 2 * y) := by
    unfold vertexTerm
    rw [hchoose, Nat.cast_sub (by omega)]
    have h2 : ((2 : ℕ) : ℝ) / D = 2 * y := by
      rw [hy]
      push_cast
      ring
    rw [h2]
    have h3 : (D : ℝ) * (D - 1) / 2 = (D : ℝ) ^ 2 * (1 - y) / 2 := by
      rw [hy]
      field_simp
    have h4 : log (2 * y) = log 2 - log D := by
      rw [log_mul two_ne_zero (by positivity), hy, one_div, log_inv]
      ring
    rw [h3, log_div (by positivity) two_ne_zero, log_mul (by positivity) h1y.ne', log_pow, h4]
    push_cast
    ring
  have a := (abs_le.mp (log_one_sub_bounds hy0 (by linarith))).1
  have b := (abs_le.mp (log_one_sub_bounds (x := 2 * y) (by linarith) (by linarith))).1
  have a' : y ^ 3 / (1 - y) ≤ y ^ 2 / 2 := by
    rw [div_le_iff₀ h1y]
    nlinarith [mul_le_mul_of_nonneg_left hy8 (sq_nonneg y)]
  have b' : (2 * y) ^ 3 / (1 - 2 * y) ≤ 32 / 3 * y ^ 3 := by
    rw [div_le_iff₀ h2y]
    have : 0 ≤ y ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hy8 this]
  have la : -y - y ^ 2 ≤ log (1 - y) := by linarith
  have lb : -(2 * y) - 2 * y ^ 2 - 32 / 3 * y ^ 3 ≤ log (1 - 2 * y) := by nlinarith
  have lb' := mul_le_mul_of_nonneg_left lb (show (0 : ℝ) ≤ D - 2 by linarith)
  have hDy : (D : ℝ) * y = 1 := by
    rw [hy]
    field_simp
  have e2 : ((D : ℝ) - 2) * (-(2 * y) - 2 * y ^ 2 - 32 / 3 * y ^ 3) =
      -2 + 2 * y - 20 / 3 * y ^ 2 + 64 / 3 * y ^ 3 := by
    have : ((D : ℝ) - 2) * (-(2 * y) - 2 * y ^ 2 - 32 / 3 * y ^ 3) =
        (D * y) * (-2 - 2 * y - 32 / 3 * y ^ 2) + 4 * y + 4 * y ^ 2 + 64 / 3 * y ^ 3 := by ring
    rw [this, hDy]
    ring
  have e3 : 8 / (D : ℝ) ^ 2 = 8 * y ^ 2 := by
    rw [hy]
    ring
  rw [e, e3]
  have : 0 ≤ y ^ 3 := by positivity
  nlinarith [sq_nonneg y]

end GrayFine
