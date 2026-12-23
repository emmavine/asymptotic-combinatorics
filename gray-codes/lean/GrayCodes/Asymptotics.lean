module

public import GrayCodes.Definitions

@[expose] public section

/-!
# Asymptotics

The analytic part: from the finite inequalities provided by the other files, we get
`log H_n / 2^n = log n − 1 + O(log n / n)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GrayCodes

namespace AsymptoticsAux

/-- Binomial bound: `∑_{j ≤ t} C(N, j) ≤ (e N / t)^t`, in logarithmic form. -/
lemma binom_sum_log_le (N t : ℕ) (ht : 1 ≤ t) (htN : t ≤ N) :
    Real.log (∑ j ∈ Finset.range (t + 1), ((N.choose j : ℕ) : ℝ)) ≤
      t * (1 + Real.log N - Real.log t) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le ht htN)
  set x : ℝ := (t : ℝ) / N with hx
  have hx0 : 0 < x := div_pos htpos hNpos
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hNpos]; exact_mod_cast htN
  set S : ℝ := ∑ j ∈ Finset.range (t + 1), ((N.choose j : ℕ) : ℝ) with hS
  have hSpos : 0 < S := by
    rw [hS]
    apply Finset.sum_pos'
    · intro i _; positivity
    · exact ⟨0, by simp, by simp⟩
  have key : S * x ^ t ≤ Real.exp t := by
    calc S * x ^ t = ∑ j ∈ Finset.range (t + 1), ((N.choose j : ℕ) : ℝ) * x ^ t := by
          rw [hS, Finset.sum_mul]
      _ ≤ ∑ j ∈ Finset.range (t + 1), x ^ j * 1 ^ (N - j) * ((N.choose j : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjt : j ≤ t := by rw [Finset.mem_range] at hj; omega
          have : x ^ t ≤ x ^ j := pow_le_pow_of_le_one hx0.le hx1 hjt
          rw [one_pow, mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ ∑ j ∈ Finset.range (N + 1), x ^ j * 1 ^ (N - j) * ((N.choose j : ℕ) : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro i _ _; positivity
      _ = (x + 1) ^ N := (add_pow x 1 N).symm
      _ ≤ Real.exp x ^ N := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) N
      _ = Real.exp t := by
          rw [← Real.exp_nat_mul, hx]; congr 1; field_simp
  have hlog := Real.log_le_log (by positivity) key
  rw [Real.log_exp, Real.log_mul hSpos.ne' (by positivity), Real.log_pow, hx,
    Real.log_div htpos.ne' hNpos.ne'] at hlog
  linarith

/-- `1 ≤ log x` as soon as `3 ≤ x`. -/
lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := by
    have := Real.exp_one_lt_d9; linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he

/-- `2k + 6 ≤ 2^k` for `k ≥ 6`. -/
lemma two_mul_add_le_two_pow (k : ℕ) (hk : 6 ≤ k) : 2 * k + 6 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have : 2 ≤ 2 ^ k := by omega
    omega

/-- With `b = ⌊log₂ n⌋ + 1`, we have `2 (b + 2) ≤ n` for `n ≥ 64`. -/
lemma nat_log_bound (n : ℕ) (hn : 64 ≤ n) : 2 * (Nat.log 2 n + 1 + 2) ≤ n := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have h3 := two_mul_add_le_two_pow _ h2
  omega

/-- `n! · e^n ≤ e · n^(n+1)` for `n ≥ 1`. -/
lemma factorial_bound (n : ℕ) (hn : 1 ≤ n) :
    ((n.factorial : ℕ) : ℝ) * Real.exp n ≤ Real.exp 1 * (n : ℝ) ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    -- exp 1 * n^(n+1) ≤ (n+1)^(n+1)
    have h1 : Real.exp (1 / (n + 1 : ℝ)) ≤ (n + 1) / n := by
      have := Real.add_one_le_exp (-(1 / (n + 1 : ℝ)))
      have h2 : Real.exp (-(1 / (n + 1 : ℝ))) * Real.exp (1 / (n + 1 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have h3 : (0:ℝ) < Real.exp (1 / (n + 1 : ℝ)) := Real.exp_pos _
      have h4 : -(1 / (n + 1 : ℝ)) + 1 = n / (n + 1) := by field_simp; ring
      rw [h4] at this
      rw [le_div_iff₀ hnpos]
      have h5 : (n : ℝ) / (n + 1) * Real.exp (1 / (n + 1 : ℝ)) ≤ 1 := by
        calc (n : ℝ) / (n + 1) * Real.exp (1 / (n + 1 : ℝ))
            ≤ Real.exp (-(1 / (n + 1 : ℝ))) * Real.exp (1 / (n + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_right this h3.le
          _ = 1 := h2
      have h6 : (n : ℝ) / (n + 1) * Real.exp (1 / (n + 1 : ℝ)) * (n + 1) = n * Real.exp (1 / (n + 1 : ℝ)) := by
        field_simp
      nlinarith
    have he : Real.exp 1 * (n : ℝ) ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
      have : Real.exp 1 = Real.exp (1 / (n + 1 : ℝ)) ^ (n + 1) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
      rw [this, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [le_div_iff₀ hnpos] at h1
      linarith
    push_cast [Nat.factorial_succ]
    rw [Real.exp_add, pow_succ ((n:ℝ) + 1) (n + 1)]
    have hfpos : (0 : ℝ) ≤ ((n.factorial : ℕ) : ℝ) := by positivity
    calc ((n : ℝ) + 1) * ((n.factorial : ℕ) : ℝ) * (Real.exp n * Real.exp 1)
        = ((n : ℝ) + 1) * Real.exp 1 * (((n.factorial : ℕ) : ℝ) * Real.exp n) := by ring
      _ ≤ ((n : ℝ) + 1) * Real.exp 1 * (Real.exp 1 * (n : ℝ) ^ (n + 1)) := by
          apply mul_le_mul_of_nonneg_left ih; positivity
      _ ≤ ((n : ℝ) + 1) * Real.exp 1 * (((n : ℝ) + 1) ^ (n + 1)) := by
          apply mul_le_mul_of_nonneg_left he; positivity
      _ = Real.exp 1 * (((n : ℝ) + 1) ^ (n + 1) * ((n : ℝ) + 1)) := by ring

/-- `log n! ≤ (n + 1) log n − n + 1`. -/
lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n.factorial : ℕ) : ℝ) ≤ (n + 1) * Real.log n - n + 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_log (by positivity) (factorial_bound n hn)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h
  push_cast at h
  linarith


/-- Upper bound: `log H_n / 2^n ≤ log n − 1 + 2 log n / n`. -/
lemma upper_bound (H P : ℕ → ℕ)
    (hup : ∀ n, 2 * H n ≤ P n)
    (hbreg : ∀ n, 1 ≤ n → (P n : ℝ) ≤ ((n.factorial : ℕ) : ℝ) ^ ((2 ^ n : ℝ) / n))
    (n : ℕ) (hn : 3 ≤ n) (hH : 0 < H n) :
    Real.log (H n) / 2 ^ n ≤ Real.log n - 1 + 2 * (Real.log n / n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogn : 1 ≤ Real.log n := one_le_log_of_three_le hn3
  have hHpos : (0 : ℝ) < H n := by exact_mod_cast hH
  have hHP : (H n : ℝ) ≤ P n := by
    have := hup n
    have : H n ≤ P n := by omega
    exact_mod_cast this
  have hf : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : Real.log (H n) ≤ (2 ^ n / n) * Real.log ((n.factorial : ℕ) : ℝ) := by
    calc Real.log (H n) ≤ Real.log (P n) := Real.log_le_log hHpos hHP
      _ ≤ Real.log (((n.factorial : ℕ) : ℝ) ^ ((2 ^ n : ℝ) / n)) :=
          Real.log_le_log (by linarith) (hbreg n (by omega))
      _ = (2 ^ n / n) * Real.log ((n.factorial : ℕ) : ℝ) := Real.log_rpow hf _
  have h2 := log_factorial_le n (by omega)
  have h3 : Real.log ((n.factorial : ℕ) : ℝ) / n ≤ Real.log n - 1 + 2 * (Real.log n / n) := by
    rw [div_le_iff₀ hnpos]
    have : (Real.log n - 1 + 2 * (Real.log n / n)) * n = n * Real.log n - n + 2 * Real.log n := by
      field_simp
    rw [this]; linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2n]
  calc Real.log (H n) ≤ (2 ^ n / n) * Real.log ((n.factorial : ℕ) : ℝ) := h1
    _ = (Real.log ((n.factorial : ℕ) : ℝ) / n) * 2 ^ n := by ring
    _ ≤ (Real.log n - 1 + 2 * (Real.log n / n)) * 2 ^ n :=
        mul_le_mul_of_nonneg_right h3 h2n.le

/-- Choice of `t`. -/
lemma exists_t (C' : ℝ) (d : ℕ) (hC'1 : 1 ≤ C') (hd3 : (3 : ℝ) ≤ d) (hdC : 2 * C' ≤ d) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ d * 2 ^ d ∧ (2 : ℝ) ^ d ≤ d * t ∧
      (t : ℝ) ≤ 2 * C' * ((2 : ℝ) ^ d / d) + 1 ∧ 2 * C' * ((2 : ℝ) ^ d / d) ≤ t := by
  have hdpos : (0 : ℝ) < d := by linarith
  have hVd : (d : ℝ) < (2 : ℝ) ^ d := by
    have : d < 2 ^ d := Nat.lt_two_pow_self
    exact_mod_cast this
  have hVpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hu1 : 1 ≤ (2 : ℝ) ^ d / d := by rw [le_div_iff₀ hdpos]; linarith
  refine ⟨⌈2 * C' * ((2 : ℝ) ^ d / d)⌉₊, ?_, ?_, ?_, ?_, Nat.le_ceil _⟩
  · have : (0 : ℝ) < 2 * C' * ((2 : ℝ) ^ d / d) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  · have ht_lt := Nat.ceil_lt_add_one (R := ℝ) (a := 2 * C' * ((2 : ℝ) ^ d / d)) (by positivity)
    have h1 : 2 * C' * ((2 : ℝ) ^ d / d) ≤ (2 : ℝ) ^ d := by
      have : 2 * C' * ((2 : ℝ) ^ d / d) = (2 * C') * (2 : ℝ) ^ d / d := by ring
      rw [this, div_le_iff₀ hdpos]
      nlinarith
    have h2 : (⌈2 * C' * ((2 : ℝ) ^ d / d)⌉₊ : ℝ) ≤ d * (2 : ℝ) ^ d := by nlinarith
    exact_mod_cast h2
  · have h0 := Nat.le_ceil (2 * C' * ((2 : ℝ) ^ d / d))
    have h1 : (2 : ℝ) ^ d / d ≤ ⌈2 * C' * ((2 : ℝ) ^ d / d)⌉₊ := by nlinarith
    rw [div_le_iff₀ hdpos] at h1
    linarith
  · exact (Nat.ceil_lt_add_one (by positivity)).le

/-- Lower bound for `log (A d t)`. -/
lemma step_A (P : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (C C' : ℝ) (d0 d t : ℕ)
    (hmarkov : ∀ d ≥ d0, ∀ t : ℕ,
      (P d : ℝ) - C * (2 ^ d / d) * P d / (t + 1) ≤ A d t)
    (hvdw : ∀ d : ℕ, ((d : ℝ) / Real.exp 1) ^ (2 ^ d) ≤ (P d : ℝ))
    (hCC' : C ≤ C') (hdd0 : d0 ≤ d) (hd1 : (1 : ℝ) ≤ d)
    (ht : 2 * C' * ((2 : ℝ) ^ d / d) ≤ t) :
    0 < A d t ∧ (2 : ℝ) ^ d * (Real.log d - 1) - Real.log 2 ≤ Real.log (A d t) := by
  have hdpos : (0 : ℝ) < d := by linarith
  have hP := hvdw d
  have hP0 : (0 : ℝ) < ((d : ℝ) / Real.exp 1) ^ (2 ^ d) := by
    apply pow_pos; exact div_pos hdpos (Real.exp_pos 1)
  have hPpos : (0 : ℝ) < P d := lt_of_lt_of_le hP0 hP
  have hlogP : (2 : ℝ) ^ d * (Real.log d - 1) ≤ Real.log (P d) := by
    have := Real.log_le_log hP0 hP
    rw [Real.log_pow, Real.log_div hdpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
    push_cast at this
    exact this
  have hA : (P d : ℝ) / 2 ≤ A d t := by
    have hm := hmarkov d hdd0 t
    have hmk : C * ((2 : ℝ) ^ d / d) * P d / (t + 1) ≤ (P d : ℝ) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have e1 : C * ((2 : ℝ) ^ d / d) * P d ≤ C' * ((2 : ℝ) ^ d / d) * P d := by
        apply mul_le_mul_of_nonneg_right _ hPpos.le
        exact mul_le_mul_of_nonneg_right hCC' (by positivity)
      have e2 : C' * ((2 : ℝ) ^ d / d) ≤ ((t : ℝ) + 1) / 2 := by linarith
      have e3 : C' * ((2 : ℝ) ^ d / d) * P d ≤ ((t : ℝ) + 1) / 2 * P d :=
        mul_le_mul_of_nonneg_right e2 hPpos.le
      have e4 : ((t : ℝ) + 1) / 2 * P d = (P d : ℝ) / 2 * (t + 1) := by ring
      linarith
    linarith
  have hApos : (0 : ℝ) < A d t := by linarith
  refine ⟨by exact_mod_cast hApos, ?_⟩
  have := Real.log_le_log (by positivity) hA
  rw [Real.log_div hPpos.ne' (by norm_num)] at this
  linarith

/-- Upper bound for `log S`. -/
lemma step_S (d t : ℕ) (hd1 : (1 : ℝ) ≤ d) (ht1 : 1 ≤ t) (htN : t ≤ d * 2 ^ d)
    (hVdt : (2 : ℝ) ^ d ≤ d * t) :
    Real.log ((∑ j ∈ Finset.range (t + 1), (d * 2 ^ d).choose j : ℕ) : ℝ) ≤
      t * (1 + 2 * Real.log d) := by
  have hdpos : (0 : ℝ) < d := by linarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have h1 := binom_sum_log_le (d * 2 ^ d) t ht1 htN
  push_cast at h1 ⊢
  have h2 : Real.log ((d : ℝ) * 2 ^ d) ≤ 2 * Real.log d + Real.log t := by
    have : (d : ℝ) * 2 ^ d ≤ (d : ℝ) ^ 2 * t := by
      have := mul_le_mul_of_nonneg_left hVdt hdpos.le
      nlinarith
    have h3 := Real.log_le_log (by positivity) this
    rw [Real.log_mul (by positivity) htpos.ne', Real.log_pow] at h3
    push_cast at h3
    linarith
  calc _ ≤ t * (1 + Real.log ((d : ℝ) * 2 ^ d) - Real.log t) := h1
    _ ≤ t * (1 + 2 * Real.log d) := by
      apply mul_le_mul_of_nonneg_left _ htpos.le; linarith

/-- Use of the lower bound for the product. -/
lemma step_H (a s h L : ℕ) (hL : 1 ≤ L) (ha : 0 < a) (h4 : a ^ L ≤ s ^ L * h) :
    0 < h ∧ (L : ℝ) * Real.log a ≤ L * Real.log s + Real.log h := by
  have hpow := pow_pos ha L
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0, mul_zero] at h4; omega
    · exact h0
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, zero_pow (by omega), zero_mul] at h4; omega
    · exact h0
  refine ⟨hh, ?_⟩
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have h4r : (a : ℝ) ^ L ≤ (s : ℝ) ^ L * h := by exact_mod_cast h4
  have := Real.log_le_log (by positivity) h4r
  rw [Real.log_pow, Real.log_mul (by positivity) hhr.ne', Real.log_pow] at this
  exact this

/-- Algebra: comparison of `Y` and `V Z`. -/
lemma alg_YZ (C' u ℓ V d c : ℝ) (hC' : 1 ≤ C') (hu : 1 ≤ u) (hℓ : 1 ≤ ℓ) (hd : 0 < d)
    (huV : V = d * u) (hc : c ≤ 1) :
    V * (ℓ - 1 - (6 * C' + 4) * ℓ / d) ≤ V * (ℓ - 1) - c - (2 * C' * u + 1) * (1 + 2 * ℓ) := by
  have e1 : V * (ℓ - 1 - (6 * C' + 4) * ℓ / d) = V * (ℓ - 1) - (6 * C' * (u * ℓ) + 4 * (u * ℓ)) := by
    rw [huV]; field_simp
  have e2 : (2 * C' * u + 1) * (1 + 2 * ℓ) = 2 * C' * u + 4 * C' * (u * ℓ) + 1 + 2 * ℓ := by ring
  rw [e1, e2]
  have f1 : C' * u ≤ C' * (u * ℓ) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
  have f2 : ℓ ≤ u * ℓ := by nlinarith
  linarith

/-- Algebra: final step. -/
lemma alg_final (W V Y Z ℓ lH : ℝ) (hW : 2 ≤ W) (hV : 0 < V) (h1 : 4 * (W - 1) * Y ≤ lH)
    (h2 : V * Z ≤ Y) (h3 : Z ≤ ℓ) : Z - ℓ / W ≤ lH / (4 * V * W) := by
  have hWpos : 0 < W := by linarith
  rw [le_div_iff₀ (by positivity)]
  have g1 : 4 * (W - 1) * (V * Z) ≤ 4 * (W - 1) * Y :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have g2 : (Z - ℓ / W) * (4 * V * W) = 4 * (W - 1) * (V * Z) + 4 * V * (Z - ℓ) := by
    field_simp; ring
  have g3 : 4 * V * (Z - ℓ) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith
  linarith

/-- Lower bound, in terms of `d` and `b` (with `n = d + b + 2`). -/
lemma lower_core (H P : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (C : ℝ) (d0 : ℕ)
    (h4 : ∀ d b t, 1 ≤ b →
      (A d t) ^ (4 * (2 ^ b - 1)) ≤
        (∑ j ∈ Finset.range (t + 1), (d * 2 ^ d).choose j) ^ (4 * (2 ^ b - 1)) * H (d + b + 2))
    (hmarkov : ∀ d ≥ d0, ∀ t : ℕ,
      (P d : ℝ) - C * (2 ^ d / d) * P d / (t + 1) ≤ A d t)
    (hvdw : ∀ d : ℕ, ((d : ℝ) / Real.exp 1) ^ (2 ^ d) ≤ (P d : ℝ)) :
    ∃ D : ℕ, ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ d ≥ D, ∀ b ≥ 1, 0 < H (d + b + 2) ∧
      Real.log d - 1 - K0 * Real.log d / d - Real.log d / 2 ^ b ≤
        Real.log (H (d + b + 2)) / 2 ^ (d + b + 2) := by
  have hC'1 : 1 ≤ max C 1 := le_max_right _ _
  have hCC' : C ≤ max C 1 := le_max_left _ _
  refine ⟨max d0 (max 3 ⌈2 * max C 1⌉₊), 6 * max C 1 + 4, by linarith, ?_⟩
  intro d hd b hb
  have hdd0 : d0 ≤ d := le_trans (le_max_left _ _) hd
  have hd3' : 3 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hdc : ⌈2 * max C 1⌉₊ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3'
  have hdC : 2 * max C 1 ≤ d := (Nat.ceil_le).mp hdc
  have hdpos : (0 : ℝ) < d := by linarith
  have hlogd : 1 ≤ Real.log d := one_le_log_of_three_le hd3
  obtain ⟨t, ht1, htN, hVdt, ht_le, ht_ge⟩ := exists_t (max C 1) d hC'1 hd3 hdC
  obtain ⟨hApos, hlogA⟩ := step_A P A C (max C 1) d0 d t hmarkov hvdw hCC' hdd0 (by linarith) ht_ge
  have hlogS := step_S d t (by linarith) ht1 htN hVdt
  have hb2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  obtain ⟨hHpos, hlog4⟩ := step_H _ _ _ (4 * (2 ^ b - 1)) (by omega) hApos (h4 d b t hb)
  refine ⟨hHpos, ?_⟩
  have hW2 : (2 : ℝ) ≤ 2 ^ b := by exact_mod_cast hb2
  have hLr : (((4 * (2 ^ b - 1) : ℕ)) : ℝ) = 4 * ((2 : ℝ) ^ b - 1) := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    push_cast [Nat.cast_sub this]
    ring
  rw [hLr] at hlog4
  have hu1 : 1 ≤ (2 : ℝ) ^ d / d := by
    have : d < 2 ^ d := Nat.lt_two_pow_self
    have : (d : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast this
    rw [le_div_iff₀ hdpos]; linarith
  have hYZ := alg_YZ (max C 1) ((2 : ℝ) ^ d / d) (Real.log d) ((2 : ℝ) ^ d) d (Real.log 2)
    hC'1 hu1 hlogd hdpos (by field_simp) (by have := Real.log_two_lt_d9; linarith)
  have hY : (2 : ℝ) ^ d * (Real.log d - 1) - Real.log 2 -
      (2 * max C 1 * ((2 : ℝ) ^ d / d) + 1) * (1 + 2 * Real.log d) ≤
      Real.log (A d t) - Real.log (∑ j ∈ Finset.range (t + 1), (d * 2 ^ d).choose j : ℕ) := by
    have : (t : ℝ) * (1 + 2 * Real.log d) ≤
        (2 * max C 1 * ((2 : ℝ) ^ d / d) + 1) * (1 + 2 * Real.log d) :=
      mul_le_mul_of_nonneg_right ht_le (by linarith)
    linarith
  have h1 : 4 * ((2 : ℝ) ^ b - 1) * ((2 : ℝ) ^ d * (Real.log d - 1) - Real.log 2 -
      (2 * max C 1 * ((2 : ℝ) ^ d / d) + 1) * (1 + 2 * Real.log d)) ≤
      Real.log (H (d + b + 2)) := by
    have := mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ 4 * ((2 : ℝ) ^ b - 1))
    linarith
  have hZ : Real.log d - 1 - (6 * max C 1 + 4) * Real.log d / d ≤ Real.log d := by
    have : 0 ≤ (6 * max C 1 + 4) * Real.log d / d := by
      apply div_nonneg _ hdpos.le; apply mul_nonneg <;> linarith
    linarith
  have h2n : (2 : ℝ) ^ (d + b + 2) = 4 * (2 : ℝ) ^ d * (2 : ℝ) ^ b := by
    rw [pow_add, pow_add]; ring
  rw [h2n]
  exact alg_final _ _ _ _ _ _ hW2 (by positivity) h1 hYZ hZ

end AsymptoticsAux

open AsymptoticsAux

/-- Asymptotics from the finite inequalities.
* `H n`: number of Hamiltonian cycles of `Q_n`;
* `P d`: number of allowed permutations of `Q_d`;
* `A d t`: those with at most `t` cycles.

Hypotheses:
* `h4`: the product bound and the classes, with `L = 4(2^b − 1)` and `N = d · 2^d` arcs;
* `hmarkov`: consequence of the cycle-count bound by Markov's inequality;
* `hvdw`: van der Waerden for `Q_d`;
* `hup` and `hbreg`: the upper bound (two orientations, then Brégman). -/
theorem asymptotics_of_bounds (H P : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (C : ℝ) (d0 : ℕ)
    (h4 : ∀ d b t, 1 ≤ b →
      (A d t) ^ (4 * (2 ^ b - 1)) ≤
        (∑ j ∈ Finset.range (t + 1), (d * 2 ^ d).choose j) ^ (4 * (2 ^ b - 1)) * H (d + b + 2))
    (hmarkov : ∀ d ≥ d0, ∀ t : ℕ,
      (P d : ℝ) - C * (2 ^ d / d) * P d / (t + 1) ≤ A d t)
    (hvdw : ∀ d : ℕ, ((d : ℝ) / Real.exp 1) ^ (2 ^ d) ≤ (P d : ℝ))
    (hup : ∀ n, 2 * H n ≤ P n)
    (hbreg : ∀ n, 1 ≤ n → (P n : ℝ) ≤ ((n.factorial : ℕ) : ℝ) ^ ((2 ^ n : ℝ) / n)) :
    ∃ K : ℝ, ∃ n0 : ℕ, ∀ n ≥ n0,
      |Real.log (H n) / 2 ^ n - (Real.log n - 1)| ≤ K * Real.log n / n := by
  obtain ⟨D, K0, hK0, hcore⟩ := lower_core H P A C d0 h4 hmarkov hvdw
  refine ⟨13 + 2 * K0, max 64 (2 * D), ?_⟩
  intro n hn
  have hn64 : 64 ≤ n := le_trans (le_max_left _ _) hn
  have hnD : 2 * D ≤ n := le_trans (le_max_right _ _) hn
  have hb2 := nat_log_bound n hn64
  have hpowk : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowk1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 n := ⟨_, rfl⟩
  rw [← hk] at hb2 hpowk hpowk1
  obtain ⟨d, hd⟩ : ∃ d, d = n - (k + 1) - 2 := ⟨_, rfl⟩
  have hdD : D ≤ d := by omega
  have hn_eq : d + (k + 1) + 2 = n := by omega
  obtain ⟨hHpos, hlow⟩ := hcore d hdD (k + 1) (by omega)
  rw [hn_eq] at hHpos hlow
  have hupper := upper_bound H P hup hbreg n (by omega) hHpos
  -- pass to real numbers
  have hnr : (64 : ℝ) ≤ n := by exact_mod_cast hn64
  have hnpos : (0 : ℝ) < n := by linarith
  have hdr : (n : ℝ) = d + k + 3 := by
    have : ((d + (k + 1) + 2 : ℕ) : ℝ) = n := by exact_mod_cast hn_eq
    push_cast at this; linarith
  have hd2 : (n : ℝ) ≤ 2 * d := by
    have : n ≤ 2 * d := by omega
    exact_mod_cast this
  have hdpos : (0 : ℝ) < d := by linarith
  have hd3 : (3 : ℝ) ≤ d := by linarith
  have hdn : (d : ℝ) ≤ n := by
    have : d ≤ n := by omega
    exact_mod_cast this
  have hlogd1 : 1 ≤ Real.log d := one_le_log_of_three_le hd3
  have hlogn1 : 1 ≤ Real.log n := one_le_log_of_three_le (by linarith)
  have hlogdn : Real.log d ≤ Real.log n := Real.log_le_log hdpos hdn
  have hW : (n : ℝ) ≤ 2 ^ (k + 1) := by
    have : n ≤ 2 ^ (k + 1) := hpowk1.le
    exact_mod_cast this
  have hk2 : (k : ℝ) ≤ 2 * Real.log n := by
    have h1 : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hpowk
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  set r : ℝ := Real.log n / n with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hnpos.le
  have hrn : r * n = Real.log n := by rw [hr]; field_simp
  -- log n - log d ≤ (k + 3) / d
  have hlog_nd : Real.log n - Real.log d ≤ (k + 3) / d := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hnpos hdpos)
    rw [Real.log_div hnpos.ne' hdpos.ne'] at h1
    have : (n : ℝ) / d - 1 = (k + 3) / d := by
      rw [hdr]; field_simp; ring
    linarith
  have hT1 : ((k : ℝ) + 3) / d ≤ 10 * r := by
    rw [div_le_iff₀ hdpos]
    have : 10 * r * (n / 2) ≤ 10 * r * d := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : 10 * r * (n / 2) = 5 * Real.log n := by rw [← hrn]; ring
    linarith
  have hT2 : K0 * Real.log d / d ≤ 2 * K0 * r := by
    rw [div_le_iff₀ hdpos]
    have : 2 * K0 * r * (n / 2) ≤ 2 * K0 * r * d := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : 2 * K0 * r * (n / 2) = K0 * Real.log n := by rw [← hrn]; ring
    have : K0 * Real.log d ≤ K0 * Real.log n := mul_le_mul_of_nonneg_left hlogdn hK0
    linarith
  have hT3 : Real.log d / 2 ^ (k + 1) ≤ r := by
    calc Real.log d / 2 ^ (k + 1) ≤ Real.log n / 2 ^ (k + 1) :=
          div_le_div_of_nonneg_right hlogdn (by positivity)
      _ ≤ Real.log n / n := div_le_div_of_nonneg_left (by linarith) hnpos hW
  have hK : (13 + 2 * K0) * Real.log n / n = (13 + 2 * K0) * r := by rw [hr]; ring
  rw [hK, abs_sub_le_iff]
  constructor
  · nlinarith
  · nlinarith

end GrayCodes
