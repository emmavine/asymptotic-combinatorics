module

public import OneFactorizations.RegularGraphs.Hypothesis
public import OneFactorizations.Entropy.Evaluation

@[expose] public section

/-!
# Consequences of the enumeration of regular graphs

* the number of regular graphs of the middle degree `d = n` on `2n` vertices, hence the asymptotics of the product `P_d`;
* the sparse formula `McKayWormald`.
-/

namespace OneFactorizations.RegularGraphs

open Finset Filter OneFactorizations.Entropy
open scoped Classical Topology

noncomputable section

lemma regMain_pos {N d : ℕ} (hd : 1 ≤ d) (hdN : d + 2 ≤ N) : 0 < regMain N d := by
  have h1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  have hx0 : (0 : ℝ) < (d : ℝ) / ((N : ℝ) - 1) := div_pos (by exact_mod_cast hd) h1
  have hx1 : (d : ℝ) / ((N : ℝ) - 1) < 1 := by
    rw [div_lt_one h1]
    have : (d : ℝ) + 2 ≤ N := by exact_mod_cast hdN
    linarith
  have hch : (0 : ℝ) < ((N - 1).choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ N - 1)
  have a := Real.rpow_pos_of_pos hx0 ((d : ℝ) / ((N : ℝ) - 1))
  have b := Real.rpow_pos_of_pos (sub_pos.2 hx1) (1 - (d : ℝ) / ((N : ℝ) - 1))
  unfold regMain
  positivity

/-- The uniform statement along a sequence of degrees `k n` on `2n` vertices. -/
lemma tendsto_regs_div_regMain (lw : LiebenauWormald) (k : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n + 2 ≤ 2 * n) :
    Tendsto (fun n => ((regs (2 * n) (k n)).card : ℝ) / regMain (2 * n) (k n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := lw (ε / 2) (by positivity)
  filter_upwards [hk, eventually_ge_atTop M] with n hn hMn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hM (2 * n) (k n) ((even_two_mul n).mul_right _) (by omega) ?_)
    (by linarith)
  have : 1 ≤ min (k n) (2 * n - k n - 1) := le_min hn.1 (by omega)
  calc M ≤ 2 * n * 1 := by omega
    _ ≤ 2 * n * min (k n) (2 * n - k n - 1) := Nat.mul_le_mul_left _ this

/-- The middle degree, in the form used by the evaluation of the product. -/
theorem tendsto_dlt_of_liebenauWormald (lw : LiebenauWormald) : Tendsto dlt atTop (𝓝 0) := by
  have hr := tendsto_regs_div_regMain lw (fun n => n) (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    omega)
  have hl := hr.log one_ne_zero
  rw [Real.log_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hr.eventually_const_lt (by norm_num : (0 : ℝ) < 1)]
    with n hn hpos
  have hF : 0 < regMain (2 * n) n := regMain_pos (by omega) (by omega)
  have hx : (n : ℝ) / (((2 * n : ℕ) : ℝ) - 1) = xn n := by
    unfold xn; push_cast; ring
  set B : ℝ := Real.sqrt 2 * (xn n ^ xn n * (1 - xn n) ^ (1 - xn n)) ^ ((2 * n).choose 2) *
    ((2 * n - 1).choose n : ℝ) ^ (2 * n) with hB
  have e : regMain (2 * n) n = B * Real.exp (1 / 4) := by
    unfold regMain
    rw [hx, hB]
    ring
  have hB0 : 0 < B := by
    rw [e] at hF
    exact pos_of_mul_pos_left hF (Real.exp_pos _).le
  have hc : ((regs (2 * n) n).card : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hpos
    exact lt_irrefl _ hpos
  unfold dlt
  rw [← hB, e, ← div_div, Real.log_div (div_ne_zero hc hB0.ne') (Real.exp_pos _).ne',
    Real.log_exp]

/-- The evaluation of the product with the enumeration input reduced to `dlt → 0`. -/
theorem productAsymptotic_of_dlt (hD : DenseExpansion) (hm : Tendsto dlt atTop (𝓝 0)) :
    ProductAsymptotic := by
  have h2 : Tendsto (fun n => stirR (2 * n)) atTop (𝓝 0) :=
    tendsto_stirR.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have h := ((((((tendsto_stirR.sub h2).add tendsto_logPart).add tendsto_C1term).add
    tendsto_C2term).sub hm).add (tendsto_Eterm hD))
  simp only [sub_zero, add_zero] at h
  have hlog : Tendsto (fun n => Real.log (Pz (2 * n) (dg n) / mainTerm n)) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact (log_ratio hn).symm
  have he := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Real.exp_log (div_pos (Pz_pos hn le_rfl) (mainTerm_pos hn))

theorem productAsymptotic_of_liebenauWormald (lw : LiebenauWormald) (hD : DenseExpansion) :
    ProductAsymptotic :=
  productAsymptotic_of_dlt hD (tendsto_dlt_of_liebenauWormald lw)

/-! ## The sparse formula -/

lemma log_one_sub_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; linarith) 1
  rw [abs_of_nonneg hx0] at h
  simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at h
  rw [add_comm] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hx (sq_nonneg x)
  norm_num
  nlinarith

lemma log_one_sub_three {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ 2 * x ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; linarith) 2
  rw [abs_of_nonneg hx0] at h
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add, pow_one,
    div_one] at h
  have e : x + x ^ (1 + 1) / (1 + 1) + Real.log (1 - x) = Real.log (1 - x) + x + x ^ 2 / 2 := by
    norm_num; ring
  rw [e] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hx (pow_nonneg hx0 3)
  norm_num
  nlinarith

/-- `log (2m-1)!!` by Stirling. -/
lemma log_doubleFactorial_odd {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((2 * m - 1).doubleFactorial : ℝ) =
      m * Real.log (2 * m) - m + Real.log 2 / 2 + (stirR (2 * m) - stirR m) := by
  have e : (2 * m).factorial = 2 ^ m * m.factorial * (2 * m - 1).doubleFactorial := by
    obtain ⟨t, ht⟩ : ∃ t, 2 * m = t + 1 := ⟨2 * m - 1, by omega⟩
    rw [← Nat.doubleFactorial_two_mul, ht, Nat.factorial_eq_mul_doubleFactorial]
    rfl
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (0 : ℝ) < ((2 * m - 1).doubleFactorial : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos _
  have h2 : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have l := congrArg (fun t : ℕ => Real.log (t : ℝ)) e
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at l
  rw [Real.log_mul (by positivity) h1.ne', Real.log_mul (by positivity) h2.ne',
    Real.log_pow] at l
  have s1 : Real.log (2 * m).factorial = stirR (2 * m) +
      ((2 * m : ℕ) * Real.log (2 * m : ℕ) - (2 * m : ℕ) +
        Real.log (2 * Real.pi * (2 * m : ℕ)) / 2) := by unfold stirR; ring
  have s2 : Real.log m.factorial = stirR m +
      (m * Real.log m - m + Real.log (2 * Real.pi * m) / 2) := by unfold stirR; ring
  rw [s1, s2] at l
  push_cast at l
  have a : Real.log (2 * m) = Real.log 2 + Real.log m := Real.log_mul two_ne_zero hm0.ne'
  have b : Real.log (2 * Real.pi * (2 * m)) = Real.log 2 + Real.log (2 * Real.pi * m) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    congr 1; ring
  rw [a, b] at l
  rw [a]
  linear_combination -l

set_option maxHeartbeats 2000000 in
/-- The exact difference of the two main terms, up to Stirling remainders. -/
lemma abs_log_regMain_sub {n k : ℕ} (hk : 1 ≤ k) (hsmall : 8 * k ^ 3 ≤ 2 * n) (hn : 4 ≤ n) :
    |(Real.log (regMain (2 * n) k) -
        Real.log (((2 * n * k - 1).doubleFactorial : ℝ) / ((k.factorial : ℝ)) ^ (2 * n) *
          Real.exp (-(((k : ℝ) ^ 2 - 1) / 4)))) + (stirR (2 * (n * k)) - stirR (n * k))|
      ≤ 20 * ((k : ℝ) ^ 3 / (2 * n)) := by
  have hkk : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  have hk2 : k + 2 ≤ 2 * n := by omega
  have h2k : 2 * k ≤ 2 * n - 1 := by omega
  have hnk : 1 ≤ n * k := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega))
  have hFpos := regMain_pos (N := 2 * n) (d := k) hk hk2
  set N : ℝ := 2 * (n : ℝ) with hN
  set M : ℝ := N - 1 with hM
  set K : ℝ := (k : ℝ) with hK
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have N8 : 8 ≤ N := by rw [hN]; linarith
  have N0 : 0 < N := by linarith
  have M0 : 0 < M := by rw [hM]; linarith
  have K1 : 1 ≤ K := by rw [hK]; exact_mod_cast hk
  have K0 : 0 < K := by linarith
  have KM : 2 * K ≤ M := by
    have : ((2 * k : ℕ) : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast h2k
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    rw [hM, hN, hK]; exact this
  set μ : ℝ := K / M with hμ
  have μ0 : 0 < μ := div_pos K0 M0
  have μh : μ ≤ 1 / 2 := by rw [hμ, div_le_iff₀ M0]; linarith
  have μ1 : 0 < 1 - μ := by linarith
  have cN : ((2 * n : ℕ) : ℝ) = N := by rw [hN]; push_cast; ring
  -- the binomial coefficient
  have hch : Real.log ((2 * n - 1).choose k : ℝ) =
      K * Real.log M + (∑ i ∈ range k, Real.log (1 - (i : ℝ) / M)) - Real.log k.factorial := by
    have e : k.factorial * (2 * n - 1).choose k = ∏ i ∈ range k, (2 * n - 1 - i) := by
      rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    have l := congrArg (fun t : ℕ => Real.log (t : ℝ)) e
    have c0 : (0 : ℝ) < ((2 * n - 1).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * n - 1)
    have f0 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have term : ∀ i ∈ range k, ((2 * n - 1 - i : ℕ) : ℝ) = M * (1 - (i : ℝ) / M) := by
      intro i hi
      rw [mem_range] at hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hM, hN]
      have : (2 * (n : ℝ) - 1) ≠ 0 := by rw [← hN, ← hM]; exact M0.ne'
      push_cast
      field_simp
    have pos : ∀ i ∈ range k, 0 < 1 - (i : ℝ) / M := by
      intro i hi
      rw [mem_range] at hi
      have : (i : ℝ) < K := by rw [hK]; exact_mod_cast hi
      rw [sub_pos, div_lt_one M0]
      linarith
    simp only [Nat.cast_mul] at l
    rw [Nat.cast_prod, prod_congr rfl term, Real.log_mul f0.ne' c0.ne',
      Real.log_prod (fun i hi => (mul_pos M0 (pos i hi)).ne'),
      sum_congr rfl fun i hi => Real.log_mul M0.ne' (pos i hi).ne',
      sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← hK] at l
    linarith
  -- the logarithm of the Liebenau-Wormald term
  have c2 : (((2 * n).choose 2 : ℕ) : ℝ) = N * M / 2 := by
    rw [Nat.cast_choose_two, cN]
  have L1 : Real.log (regMain (2 * n) k) = Real.log 2 / 2 + 1 / 4 +
      N * M / 2 * (μ * Real.log μ + (1 - μ) * Real.log (1 - μ)) +
      N * Real.log ((2 * n - 1).choose k : ℝ) := by
    have a := Real.rpow_pos_of_pos μ0 μ
    have b := Real.rpow_pos_of_pos μ1 (1 - μ)
    have c0 : (0 : ℝ) < ((2 * n - 1).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * n - 1)
    have s2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    unfold regMain
    rw [cN, ← hM, ← hK, ← hμ]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero s2.ne' (Real.exp_pos _).ne')
        (pow_ne_zero _ (mul_pos a b).ne')) (pow_ne_zero _ c0.ne'),
      Real.log_mul (mul_ne_zero s2.ne' (Real.exp_pos _).ne') (pow_ne_zero _ (mul_pos a b).ne'),
      Real.log_mul s2.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_pow,
      Real.log_mul a.ne' b.ne', Real.log_rpow μ0, Real.log_rpow μ1, Real.log_exp,
      Real.log_sqrt zero_le_two, c2, cN]
  -- the logarithm of the McKay-Wormald term
  have L2 : Real.log (((2 * n * k - 1).doubleFactorial : ℝ) / ((k.factorial : ℝ)) ^ (2 * n) *
        Real.exp (-((K ^ 2 - 1) / 4))) =
      N * K / 2 * Real.log (N * K) - N * K / 2 + Real.log 2 / 2 +
        (stirR (2 * (n * k)) - stirR (n * k)) - N * Real.log k.factorial - (K ^ 2 - 1) / 4 := by
    have d0 : (0 : ℝ) < ((2 * n * k - 1).doubleFactorial : ℝ) := by
      exact_mod_cast Nat.doubleFactorial_pos _
    have f0 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [Real.log_mul (div_ne_zero d0.ne' (pow_ne_zero _ f0.ne')) (Real.exp_pos _).ne',
      Real.log_div d0.ne' (pow_ne_zero _ f0.ne'), Real.log_pow, Real.log_exp, cN,
      show 2 * n * k - 1 = 2 * (n * k) - 1 by rw [mul_assoc],
      log_doubleFactorial_odd hnk]
    have e1 : (2 : ℝ) * ((n * k : ℕ) : ℝ) = N * K := by rw [hN, hK]; push_cast; ring
    have e2 : ((n * k : ℕ) : ℝ) = N * K / 2 := by rw [← e1]; ring
    rw [e1, e2]
    ring
  -- Taylor expansions
  set r1 := Real.log (1 - 1 / N) + 1 / N with hr1
  set r2 := Real.log (1 - μ) + μ + μ ^ 2 / 2 with hr2
  set r3 : ℕ → ℝ := fun i => Real.log (1 - (i : ℝ) / M) + (i : ℝ) / M with hr3
  have b1 : |r1| ≤ 2 * (1 / N) ^ 2 := by
    refine log_one_sub_two (by positivity) ?_
    rw [div_le_iff₀ N0]; linarith
  have b2 : |r2| ≤ 2 * μ ^ 3 := log_one_sub_three μ0.le μh
  have b3 : ∀ i ∈ range k, |r3 i| ≤ 2 * μ ^ 2 := by
    intro i hi
    rw [mem_range] at hi
    have iK : (i : ℝ) ≤ K := by rw [hK]; exact_mod_cast hi.le
    have h0 : 0 ≤ (i : ℝ) / M := by positivity
    have h1 : (i : ℝ) / M ≤ μ := div_le_div_of_nonneg_right iK M0.le
    refine (log_one_sub_two h0 (h1.trans μh)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) zero_le_two
  have gauss : ∑ i ∈ range k, (i : ℝ) = K * (K - 1) / 2 := by
    have : ∀ t : ℕ, ∑ i ∈ range t, (i : ℝ) = t * ((t : ℝ) - 1) / 2 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [this, hK]
  have S : ∑ i ∈ range k, Real.log (1 - (i : ℝ) / M) =
      -(K * (K - 1) / 2) / M + ∑ i ∈ range k, r3 i := by
    have e : ∀ i ∈ range k, Real.log (1 - (i : ℝ) / M) = r3 i - (i : ℝ) / M := by
      intro i _; simp only [hr3]; ring
    rw [sum_congr rfl e, sum_sub_distrib, ← sum_div, gauss]
    ring
  have logs : Real.log μ = Real.log K - Real.log M := Real.log_div K0.ne' M0.ne'
  have lNK : Real.log (N * K) = Real.log N + Real.log K := Real.log_mul N0.ne' K0.ne'
  have lM : Real.log M = Real.log N + (r1 - 1 / N) := by
    have h1 : 0 < 1 - 1 / N := by
      rw [sub_pos, div_lt_one N0]; linarith
    have e : M = N * (1 - 1 / N) := by
      rw [hM]; field_simp
    rw [e, Real.log_mul N0.ne' h1.ne', hr1]
    ring
  have l1μ : Real.log (1 - μ) = r2 - μ - μ ^ 2 / 2 := by rw [hr2]; ring
  -- the difference
  have total : (Real.log (regMain (2 * n) k) -
        Real.log (((2 * n * k - 1).doubleFactorial : ℝ) / ((k.factorial : ℝ)) ^ (2 * n) *
          Real.exp (-((K ^ 2 - 1) / 4)))) + (stirR (2 * (n * k)) - stirR (n * k)) =
      -(K ^ 2 / (4 * M)) + K / (2 * M) + N * K ^ 3 / (4 * M ^ 2) + N * K / 2 * r1 +
        N * (M - K) / 2 * r2 + N * ∑ i ∈ range k, r3 i := by
    rw [L1, L2, hch, S, lNK, logs, l1μ, lM]
    have hNM : N = M + 1 := by rw [hM]; ring
    have M1 : M + 1 ≠ 0 := by rw [← hNM]; exact N0.ne'
    rw [hμ, hNM]
    field_simp
    ring
  rw [total]
  -- bounds
  have NM : N ≤ 2 * M := by rw [hM]; linarith
  set Q : ℝ := K ^ 3 / N with hQ
  have Q0 : 0 ≤ Q := by positivity
  have K2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ K1 (by norm_num)
  have K13 : K ≤ K ^ 3 := le_self_pow₀ K1 (by norm_num)
  have e1 : K ^ 2 / (4 * M) ≤ Q := by
    rw [hQ, div_le_div_iff₀ (by positivity) N0]
    have := mul_le_mul K2 NM N0.le (by positivity)
    nlinarith [mul_pos (pow_pos K0 3) M0]
  have e2 : K / (2 * M) ≤ Q := by
    rw [hQ, div_le_div_iff₀ (by positivity) N0]
    exact mul_le_mul K13 NM N0.le (by positivity)
  have NM2 : N ^ 2 ≤ 4 * M ^ 2 := by
    have := pow_le_pow_left₀ N0.le NM 2
    linarith
  have e3 : N * K ^ 3 / (4 * M ^ 2) ≤ Q := by
    rw [hQ, div_le_div_iff₀ (by positivity) N0]
    have := mul_le_mul_of_nonneg_left NM2 (pow_nonneg K0.le 3)
    nlinarith
  have e4 : |N * K / 2 * r1| ≤ Q := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ N * K / 2)]
    refine (mul_le_mul_of_nonneg_left b1 (by positivity)).trans ?_
    have : N * K / 2 * (2 * (1 / N) ^ 2) = K / N := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right K13 N0.le
  have NK : N * K ^ 3 / M ^ 2 ≤ 4 * Q := by
    rw [hQ, mul_div_assoc', div_le_div_iff₀ (by positivity) N0]
    have := mul_le_mul_of_nonneg_left NM2 (pow_nonneg K0.le 3)
    nlinarith
  have e5 : |N * (M - K) / 2 * r2| ≤ 4 * Q := by
    have h0 : 0 ≤ N * (M - K) / 2 := by
      have : 0 ≤ M - K := by linarith
      positivity
    rw [abs_mul, abs_of_nonneg h0]
    have h1 : N * (M - K) / 2 ≤ N * M / 2 := by
      have := mul_le_mul_of_nonneg_left (show M - K ≤ M by linarith) N0.le
      linarith
    refine (mul_le_mul h1 b2 (abs_nonneg _) (by positivity)).trans ?_
    have : N * M / 2 * (2 * μ ^ 3) = N * K ^ 3 / M ^ 2 := by
      rw [hμ]; field_simp
    rw [this]; exact NK
  have e6 : |N * ∑ i ∈ range k, r3 i| ≤ 8 * Q := by
    rw [abs_mul, abs_of_nonneg N0.le]
    have h1 : |∑ i ∈ range k, r3 i| ≤ K * (2 * μ ^ 2) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b3).trans_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h1 N0.le).trans ?_
    have : N * (K * (2 * μ ^ 2)) = 2 * (N * K ^ 3 / M ^ 2) := by
      rw [hμ]; field_simp
    rw [this]; linarith
  have p1 : 0 ≤ K ^ 2 / (4 * M) := by positivity
  have p2 : 0 ≤ K / (2 * M) := by positivity
  have p3 : 0 ≤ N * K ^ 3 / (4 * M ^ 2) := by positivity
  have f4 := abs_le.1 e4
  have f5 := abs_le.1 e5
  have f6 := abs_le.1 e6
  have goal : 20 * (K ^ 3 / N) = 20 * Q := rfl
  rw [goal, abs_le]
  constructor <;> linarith [f4.1, f4.2, f5.1, f5.2, f6.1, f6.2]

/-- **The McKay-Wormald sparse formula follows from Liebenau-Wormald, Corollary 1.5.** -/
theorem mcKayWormald_of_liebenauWormald (lw : LiebenauWormald) : McKayWormald := by
  intro k hk1 hk3
  have small : ∀ᶠ n in atTop, 1 ≤ k n ∧ 8 * k n ^ 3 ≤ 2 * n ∧ 4 ≤ n := by
    filter_upwards [hk1, hk3.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
      eventually_ge_atTop 4] with n h1 h3 h4
    refine ⟨h1, ?_, h4⟩
    have hn0 : (0 : ℝ) < 2 * n := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast h4
      linarith
    rw [div_le_iff₀ hn0] at h3
    have : (8 : ℝ) * (k n : ℝ) ^ 3 ≤ 2 * n := by linarith
    exact_mod_cast this
  have hr := tendsto_regs_div_regMain lw k (by
    filter_upwards [small] with n hn
    have : k n ≤ k n ^ 3 := Nat.le_self_pow (by norm_num) _
    omega)
  set F : ℕ → ℝ := fun n => ((2 * n * k n - 1).doubleFactorial : ℝ) / ((k n).factorial : ℝ) ^ (2 * n) *
    Real.exp (-(((k n : ℝ) ^ 2 - 1) / 4)) with hF
  have Fpos : ∀ n, 0 < F n := by
    intro n
    have d0 : (0 : ℝ) < ((2 * n * k n - 1).doubleFactorial : ℝ) := by
      exact_mod_cast Nat.doubleFactorial_pos _
    have f0 : (0 : ℝ) < ((k n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    simp only [hF]
    positivity
  have hnk : Tendsto (fun n => n * k n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [hk1] with n hn
    exact Nat.le_mul_of_pos_right n hn
  have h2nk : Tendsto (fun n => 2 * (n * k n)) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) hnk
  have hs : Tendsto (fun n => stirR (2 * (n * k n)) - stirR (n * k n)) atTop (𝓝 0) := by
    simpa using (tendsto_stirR.comp h2nk).sub (tendsto_stirR.comp hnk)
  have hd : Tendsto (fun n => Real.log (regMain (2 * n) (k n)) - Real.log (F n)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => (Real.log (regMain (2 * n) (k n)) - Real.log (F n)) +
        (stirR (2 * (n * k n)) - stirR (n * k n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n => 20 * (((k n : ℝ) ^ 3) / (2 * n))) ?_
        (by simpa using hk3.const_mul 20)
      filter_upwards [small] with n hn
      rw [Real.norm_eq_abs]
      exact abs_log_regMain_sub hn.1 hn.2.1 hn.2.2
    have := hsum.sub hs
    rw [sub_zero] at this
    exact this.congr fun n => by ring
  have hq : Tendsto (fun n => regMain (2 * n) (k n) / F n) atTop (𝓝 1) := by
    have he := (Real.continuous_exp.tendsto 0).comp hd
    rw [Real.exp_zero] at he
    refine he.congr' ?_
    filter_upwards [small] with n hn
    have : k n ≤ k n ^ 3 := Nat.le_self_pow (by norm_num) _
    have G0 : 0 < regMain (2 * n) (k n) := regMain_pos hn.1 (by omega)
    simp only [Function.comp]
    rw [Real.exp_sub, Real.exp_log G0, Real.exp_log (Fpos n)]
  have h := hr.mul hq
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [small] with n hn
  have : k n ≤ k n ^ 3 := Nat.le_self_pow (by norm_num) _
  have G0 : 0 < regMain (2 * n) (k n) := regMain_pos hn.1 (by omega)
  exact div_mul_div_cancel₀ G0.ne'

end

end OneFactorizations.RegularGraphs
