module

public import Jackson.Reserves
public import Jackson.PhaseOrd

/-! # The ordinary game is won up to a constant number of rounds -/

@[expose] public section

namespace Jackson
open Function Finset

variable {N : ℕ}

/-- Powers of the large parameter. -/
structure Pows (x M : ℝ) : Prop where
  x1 : 1 ≤ x
  M0 : 0 ≤ M
  Mx : M ≤ x
  up : ∀ k : ℕ, k ≤ 199 → x ^ k ≤ x ^ 199
  top : M * x ^ 199 ≤ x ^ 200

lemma pows {x M : ℝ} (h1 : 1 ≤ x) (h0 : 0 ≤ M) (h : M ≤ x) : Pows x M :=
  ⟨h1, h0, h, fun _ hk => pow_le_pow_right₀ h1 hk, by
    rw [show x ^ 200 = x * x ^ 199 from pow_succ' x 199]; exact mul_le_mul_of_nonneg_right h (by positivity)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- The numbers of the ordinary clearing phase. -/
lemma ord_numbers (b : ℕ) {t : ℕ} {x : ℝ} (hx : Scale t x) (hX : 1000 * (b + 10 : ℝ) ≤ x) :
    ∃ q T l : ℕ, (b + 3) * (q * (Dd t + 3) + 2 * (t + 1) * (Dd t + 3)) < q * T ∧
      3 * T + 2 * (lam t * (2 * (q + 2) + 12)) + (b + 1) * (2 * (t + 1)) < lam t * (t - 2 * (gg (nxt t) + (2 + 0) * lam t)) ∧
      Dd t + 3 + (gg (nxt t) + 3) ≤ l ∧ q + 6 ≤ l ∧ 0 < t ∧ 2 * lam t ≤ t ∧
      (2 + 0) * lam t + gg (nxt t) ≤ gg t ∧ T + 2 * nxt t + Dd (nxt t) + 1 ≤ 2 * t ∧ Dd t + 2 ≤ 2 * nxt t ∧
      3 * T + 2 * (2 * (t + 1) + Dd t) + 2 * (lam t * 12) + (b + 1) * (2 * (t + 1)) < lam t * (t - 2 * (gg (nxt t) + (2 + 0) * lam t)) ∧
      ((b + 1 + 4 * lam t + gg (nxt t) + 7 : ℕ) : ℝ) * (2 * x) ≤ Dd (nxt t) ∧ 2 * x ^ 2 ≤ Dd (nxt t) ∧
      (l : ℝ) * (2 * x) + 2 * x ^ 2 + T + (2 : ℕ) * nxt t + 1 ≤ (2 : ℕ) * (t : ℝ) ∧
      ((2 : ℕ) : ℝ) * (nxt t + 1) + gg (nxt t) + 1 + (2 : ℕ) ≤ x ^ 198 := by
  obtain ⟨tx, n1, n2, D0, D1, D2, D3, g1, g2, g3, l1, l2, -, -, -⟩ := hx
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  have hP := pows x1 (by positivity) hX
  obtain ⟨D, hD⟩ : ∃ D, D = Dd t + 3 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = lam t * (t - 2 * (gg (nxt t) + (2 + 0) * lam t)) := ⟨_, rfl⟩
  rw [← hD, ← hR]
  have Dr : (D:ℝ) = Dd t + 3 := by rw [hD]; push_cast; ring
  obtain ⟨q, hq⟩ : ∃ q, q = t / (D * D) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (b + 3) * (D + (2 * (t + 1) * D / q + 1)) + 1 := ⟨_, rfl⟩
  -- size of `q`
  have x10 : 1000 ≤ x ^ 10 := by
    have := le_self_pow₀ x1 (show 10 ≠ 0 by norm_num); linarith
  have Dl : x ^ 10 ≤ D := by rw [Dr]; linarith
  have Du : (D:ℝ) ≤ 2 * x ^ 10 := by rw [Dr]; linarith
  have Dp : (0:ℝ) < D := by linarith
  have DD : (0:ℝ) < D * D := by positivity
  have DD1 : (D:ℝ) * D ≤ 4 * x ^ 20 := by
    have := mul_le_mul Du Du Dp.le (by positivity)
    refine this.trans (le_of_eq ?_); ring
  have qu : (q:ℝ) ≤ x ^ 180 := by
    rw [hq]
    refine (Nat.cast_div_le).trans ?_
    push_cast
    rw [div_le_iff₀ DD, tx, show x ^ 200 = x ^ 180 * (x ^ 10 * x ^ 10) by rw [← pow_add, ← pow_add]]
    exact mul_le_mul_of_nonneg_left (mul_le_mul Dl Dl (by positivity) Dp.le) (by positivity)
  have ql : x ^ 179 ≤ q := by
    have h1 : (t:ℝ) < (q + 1) * (D * D) := by
      have := Nat.lt_div_mul_add (a := t) (b := D * D) (by exact_mod_cast DD)
      have h2 : t < (q + 1) * (D * D) := by rw [hq]; linarith
      exact_mod_cast h2
    have h2 : (q + 1 : ℝ) * (D * D) ≤ (q + 1) * (4 * x ^ 20) := mul_le_mul_of_nonneg_left DD1 (by positivity)
    have h3 : x ^ 180 < 4 * (q + 1) := by
      by_contra hc; push Not at hc
      have h4 : (4 * (q + 1) : ℝ) * x ^ 20 ≤ x ^ 180 * x ^ 20 := mul_le_mul_of_nonneg_right hc (by positivity)
      rw [← pow_add] at h4
      rw [tx] at h1; norm_num at h4; linarith
    have h5 : 1000 * x ^ 179 ≤ x ^ 180 := by
      rw [show x ^ 180 = x * x ^ 179 from pow_succ' x 179]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : 1 ≤ x ^ 179 := one_le_pow₀ x1
    linarith
  have x179 : 1 ≤ x ^ 179 := one_le_pow₀ x1
  have q0 : 0 < q := by have : (0:ℝ) < q := by linarith
                        exact_mod_cast this
  have qr : (0:ℝ) < q := by exact_mod_cast q0
  have x200 : 1000 ≤ x ^ 200 := by have := le_self_pow₀ x1 (show 200 ≠ 0 by norm_num); linarith
  -- size of `T`
  have Tu : (T:ℝ) ≤ x ^ 34 := by
    have h1 : ((2 * (t + 1) * D / q : ℕ) : ℝ) ≤ 6 * x ^ 31 := by
      refine (Nat.cast_div_le).trans ?_
      push_cast
      rw [div_le_iff₀ qr, tx]
      have h2 : 2 * (x ^ 200 + 1) * D ≤ (3 * x ^ 200) * (2 * x ^ 10) := mul_le_mul (by linarith) Du Dp.le (by positivity)
      have h3 : 6 * x ^ 31 * x ^ 179 ≤ 6 * x ^ 31 * q := mul_le_mul_of_nonneg_left ql (by positivity)
      have h4 : (3 * x ^ 200) * (2 * x ^ 10) = 6 * x ^ 31 * x ^ 179 := by
        rw [mul_assoc (6:ℝ), ← pow_add, show (31 + 179 : ℕ) = 200 + 10 by norm_num, pow_add]; ring
      linarith
    have h5 : (T:ℝ) = (b + 3) * (D + (((2 * (t + 1) * D / q : ℕ) : ℝ) + 1)) + 1 := by rw [hT]; push_cast; ring
    have x31 : x ^ 10 ≤ x ^ 31 := pow_le_pow_right₀ x1 (by norm_num)
    have h6 : (D:ℝ) + (((2 * (t + 1) * D / q : ℕ) : ℝ) + 1) ≤ 9 * x ^ 31 := by linarith
    have h7 : ((b:ℝ) + 3) * (D + (((2 * (t + 1) * D / q : ℕ) : ℝ) + 1)) ≤ x * (9 * x ^ 31) := mul_le_mul (by linarith) h6 (by positivity) x0.le
    have h8 : x * (9 * x ^ 31) + 1 ≤ x ^ 34 := by
      have a1 : x ^ 34 = x ^ 2 * (x * x ^ 31) := by ring
      have a2 : 10 ≤ x ^ 2 := by nlinarith
      have a3 : 1 ≤ x * x ^ 31 := by rw [← pow_succ']; exact one_le_pow₀ x1
      have a4 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ x * x ^ 31 by positivity)
      rw [a1]; linarith
    linarith
  have qD : (b + 3) * (q * D + 2 * (t + 1) * D) < q * T := by
    have h2 : 2 * (t + 1) * D < q * (2 * (t + 1) * D / q + 1) := Nat.lt_mul_div_succ _ q0
    have h3 : (b + 3) * (q * D + 2 * (t + 1) * D) ≤ (b + 3) * (q * D + q * (2 * (t + 1) * D / q + 1)) := Nat.mul_le_mul_left _ (by omega)
    have h4 : q * T = (b + 3) * (q * D + q * (2 * (t + 1) * D / q + 1)) + q := by rw [hT]; ring
    omega
  -- the reserves
  have Rl : (x - 1) * (x ^ 200 - 8 * x) ≤ R := by
    rw [hR]; push_cast
    have h1 : (t:ℝ) ≤ ((t - 2 * (gg (nxt t) + (2 + 0) * lam t) : ℕ) : ℝ) + 2 * (gg (nxt t) + 2 * lam t) := by
      exact_mod_cast (show t ≤ t - 2 * (gg (nxt t) + (2 + 0) * lam t) + 2 * (gg (nxt t) + 2 * lam t) by omega)
    have h2 : 0 ≤ x ^ 200 - 8 * x := by
      have := hP.up 1 (by norm_num); have := hP.top; rw [pow_one] at *
      have h3 : 8 * x ^ 199 ≤ 1000 * (b + 10) * x ^ 199 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact mul_le_mul l1 (by rw [tx] at h1; linarith) h2 (Nat.cast_nonneg _)
  have key : (4 * (b + 1) + 20) * x ^ 200 ≤ R := by
    refine le_trans ?_ Rl
    have h1 : 8 * x ≤ x ^ 200 / 2 := by
      have := hP.up 1 (by norm_num); have := hP.top; rw [pow_one] at *
      have h3 : 16 * x ^ 199 ≤ 1000 * (b + 10) * x ^ 199 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h2 : (x - 1) * (x ^ 200 / 2) ≤ (x - 1) * (x ^ 200 - 8 * x) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine le_trans ?_ h2
    have h3 : (4 * (b + 1) + 20 : ℝ) ≤ (x - 1) / 2 := by linarith
    have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ x ^ 200 by positivity)
    linarith
  -- small terms
  have small : ∀ k : ℕ, k ≤ 199 → 10000 * x ^ k ≤ x ^ 200 := fun k hk => by
    have h1 := hP.up k hk
    have h2 := hP.top
    have h3 : 10000 * x ^ 199 ≤ 1000 * (b + 10) * x ^ 199 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have s1 := small 1 (by norm_num); rw [pow_one] at s1
  have s2 := small 2 (by norm_num)
  have s5 := small 5 (by norm_num)
  have s10 := small 10 (by norm_num)
  have s34 := small 34 (by norm_num)
  have s100 := small 100 (by norm_num)
  have s180 := small 180 (by norm_num)
  have s181 := small 181 (by norm_num)
  have e181 : x * x ^ 180 = x ^ 181 := (pow_succ' x 180).symm
  have e11 : x * x ^ 10 ≤ x ^ 181 := by rw [← pow_succ']; exact pow_le_pow_right₀ x1 (by norm_num)
  have ex2 : x ^ 2 ≤ x ^ 181 := pow_le_pow_right₀ x1 (by norm_num)
  have xx : x * x = x ^ 2 := by ring
  have lq : (lam t : ℝ) * (2 * (q + 2) + 12) ≤ 18 * x ^ 181 := by
    have h1 : (lam t : ℝ) * (2 * (q + 2) + 12) ≤ x * (18 * x ^ 180) := by
      refine mul_le_mul l2 ?_ (by positivity) x0.le
      have : 1 ≤ x ^ 180 := one_le_pow₀ x1
      linarith
    linarith
  have bt : ((b:ℝ) + 1) * (2 * (t + 1)) ≤ 3 * (b + 1) * x ^ 200 := by
    rw [tx]
    have : 2 * (x ^ 200 + 1) ≤ 3 * x ^ 200 := by linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ (b:ℝ) + 1 by positivity)
    linarith
  have b2 : 0 ≤ (b:ℝ) * x ^ 200 := by positivity
  refine ⟨q, T, D + (gg (nxt t) + 3) + q + 6, qD, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (3:ℝ) * T + 2 * (lam t * (2 * (q + 2) + 12)) + (b + 1) * (2 * (t + 1)) < R := by linarith
    exact_mod_cast this
  · have : (0:ℝ) < t := by rw [tx]; positivity
    exact_mod_cast this
  · have : (2:ℝ) * lam t ≤ t := by rw [tx]; linarith
    exact_mod_cast this
  · have : ((2:ℝ) + 0) * lam t + gg (nxt t) ≤ gg t := by nlinarith
    exact_mod_cast this
  · have : (T:ℝ) + 2 * nxt t + Dd (nxt t) + 1 ≤ 2 * t := by rw [tx]; linarith
    exact_mod_cast this
  · have h1 : 100 * x ^ 10 ≤ x ^ 100 := by
      have a1 : x ^ 100 = x ^ 90 * x ^ 10 := by rw [← pow_add]
      have a2 : x ≤ x ^ 90 := le_self_pow₀ x1 (by norm_num)
      rw [a1]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : (Dd t : ℝ) + 2 ≤ 2 * nxt t := by linarith
    exact_mod_cast this
  · have : (3:ℝ) * T + 2 * (2 * (t + 1) + Dd t) + 2 * (lam t * 12) + (b + 1) * (2 * (t + 1)) < R := by
      have h1 : (t:ℝ) = x ^ 200 := tx
      linarith
    exact_mod_cast this
  · push_cast
    refine le_trans ?_ D2
    have h1 : (b:ℝ) + 1 + 4 * lam t + gg (nxt t) + 7 ≤ 7 * x := by linarith
    refine (mul_le_mul_of_nonneg_right h1 (by linarith)).trans ?_
    have a1 : x ^ 5 = x ^ 3 * x ^ 2 := by ring
    have a2 : x ≤ x ^ 3 := le_self_pow₀ x1 (by norm_num)
    have a3 := mul_le_mul_of_nonneg_right (show 1000 ≤ x ^ 3 by linarith) (sq_nonneg x)
    rw [a1]; nlinarith
  · refine le_trans ?_ D2
    have a1 : x ^ 5 = x ^ 3 * x ^ 2 := by ring
    have a2 : x ≤ x ^ 3 := le_self_pow₀ x1 (by norm_num)
    have a3 := mul_le_mul_of_nonneg_right (show 1000 ≤ x ^ 3 by linarith) (sq_nonneg x)
    rw [a1]; linarith
  · push_cast
    have h1 : (D:ℝ) + (gg (nxt t) + 3) + q + 6 ≤ 2 * x ^ 10 + 2 * x + 9 + x ^ 180 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * x by linarith)
    have h3 : (2 * x ^ 10 + 2 * x + 9 + x ^ 180) * (2 * x) = 4 * (x * x ^ 10) + 4 * (x * x) + 18 * x + 2 * (x * x ^ 180) := by ring
    rw [h3, e181, xx] at h2
    rw [tx]; linarith
  · push_cast
    have a1 : x ^ 198 = x ^ 98 * x ^ 100 := by rw [← pow_add]
    have a2 : x ≤ x ^ 98 := le_self_pow₀ x1 (by norm_num)
    have a3 := mul_le_mul_of_nonneg_right (show 1000 ≤ x ^ 98 by linarith) (show 0 ≤ x ^ 100 by positivity)
    have a4 : x ≤ x ^ 100 := le_self_pow₀ x1 (by norm_num)
    rw [a1]; linarith

end Jackson
