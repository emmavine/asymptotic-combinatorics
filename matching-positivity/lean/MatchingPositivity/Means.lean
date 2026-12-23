module

public import MatchingPositivity.LogBound
public import MatchingPositivity.Statement

/-! # The deterministic gain -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

/-! ### Functions with nonnegative differences -/

lemma eval_last (n : ℕ) (f : ℕ → ℝ) : f n = ∑ j ∈ range (n + 1), ncoef n f j := by
  conv_lhs => rw [newton n f le_rfl]
  refine sum_congr rfl fun j hj => ?_
  have : (0 : ℝ) < n.choose j := by
    exact_mod_cast Nat.choose_pos (by have := mem_range.1 hj; omega)
  rw [bas, div_self this.ne', mul_one]

lemma ncoef_nonneg_of {n : ℕ} {f : ℕ → ℝ} (h : nnorm n 1 f ≤ f n) {j : ℕ} (hj : j ≤ n) :
    0 ≤ ncoef n f j := by
  rw [eval_last n f] at h
  simp only [nnorm, one_pow, mul_one] at h
  have h1 : ∑ j ∈ range (n + 1), (|ncoef n f j| - ncoef n f j) ≤ 0 := by
    rw [sum_sub_distrib]; linarith
  have h2 := single_le_sum (f := fun j => |ncoef n f j| - ncoef n f j)
    (fun j _ => sub_nonneg.2 (le_abs_self _)) (mem_range.2 (Nat.lt_succ_of_le hj))
  have h3 : |ncoef n f j| ≤ ncoef n f j := by
    have := h2.trans h1; linarith
  exact (abs_nonneg _).trans h3

lemma nnorm_of_nonneg {n : ℕ} {f : ℕ → ℝ} (h : ∀ j ≤ n, 0 ≤ ncoef n f j) : nnorm n 1 f ≤ f n := by
  rw [eval_last n f, nnorm]
  refine le_of_eq (sum_congr rfl fun j hj => ?_)
  rw [abs_of_nonneg (h j (by have := mem_range.1 hj; omega)), one_pow, mul_one]

lemma pow_am {n : ℕ} {f : ℕ → ℝ} (h : nnorm n 1 f ≤ f n) (m : ℕ) :
    nnorm n 1 (fun i => f i ^ m) ≤ f n ^ m :=
  (nnorm_pow_le le_rfl f m).trans (pow_le_pow_left₀ (nnorm_nonneg zero_le_one _) h m)

lemma diff_nonneg_of {n : ℕ} {f : ℕ → ℝ} (h : nnorm n 1 f ≤ f n) {j : ℕ} (hj : j ≤ n) :
    0 ≤ (fwdDiff 1)^[j] f 0 := by
  have h1 := ncoef_nonneg_of h hj
  have h2 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  exact nonneg_of_mul_nonneg_right h1 h2

/-- `-log (1 - x)` for a function with nonnegative differences -/
lemma neg_log_diff {n : ℕ} {x : ℕ → ℝ} (h : nnorm n 1 x ≤ x n) (hx : ∀ i ≤ n, |x i| < 1)
    {j : ℕ} (hj : j ≤ n) (m : ℕ) :
    (fwdDiff 1)^[j] (fun i => x i ^ (m + 1) / (m + 1)) 0 ≤
      (fwdDiff 1)^[j] (fun i => -Real.log (1 - x i)) 0 := by
  have hs : HasSum (fun m : ℕ => (fwdDiff 1)^[j] (fun i => x i ^ (m + 1) / ((m : ℝ) + 1)) 0)
      ((fwdDiff 1)^[j] (fun i => -Real.log (1 - x i)) 0) := by
    simp only [fwd_eq_sum]
    refine hasSum_sum fun k hk => HasSum.mul_left _ ?_
    exact Real.hasSum_pow_div_log_of_abs_lt_one (hx k (by have := mem_range.1 hk; omega))
  refine le_hasSum hs m fun m' _ => ?_
  have h1 := diff_nonneg_of (pow_am h (m' + 1)) hj
  have h2 : (fwdDiff 1)^[j] (fun i => x i ^ (m' + 1) / ((m' : ℝ) + 1)) 0 =
      (fwdDiff 1)^[j] (fun i => x i ^ (m' + 1)) 0 / ((m' : ℝ) + 1) := by
    simp only [fwd_eq_sum, sum_div]; exact sum_congr rfl fun _ _ => by ring
  rw [h2]; positivity

lemma lin_am (n : ℕ) {N : ℝ} (hN : 0 < N) :
    nnorm n 1 (fun i => (i : ℝ) / N) ≤ (n : ℝ) / N := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nnorm, ncoef]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [nnorm_repr (c := fun j => if j = 1 then (n : ℝ) / N else 0)]
  · refine le_of_eq ?_
    rw [sum_eq_single 1]
    · simp; positivity
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · intro i _
    rw [sum_eq_single 1]
    · simp [bas]; field_simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (mem_range.2 (by omega)) h

lemma inv_diff {n s : ℕ} (hs : s < n) : (fwdDiff 1)^[s] (fun i : ℕ => 1 / (2 * ((n : ℝ) - i))) 0 =
    s.factorial / (2 * n.descFactorial (s + 1)) := by
  have h := fwd_inv (a := n) (k := 1) s 0 (by
    push_cast; have : (s : ℝ) + 1 ≤ n := by exact_mod_cast hs
    linarith)
  have e : (fwdDiff 1)^[s] (fun i : ℕ => 1 / (2 * ((n : ℝ) - i))) 0 =
      1 / 2 * (fwdDiff 1)^[s] (fun m : ℕ => (∏ t ∈ range 1, ((n : ℝ) - m - t))⁻¹) 0 := by
    simp only [fwd_eq_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp; ring
  have e2 : ((n.descFactorial (s + 1) : ℕ) : ℝ) = ∏ t ∈ range (1 + s), ((n : ℝ) - (0 : ℕ) - t) := by
    rw [Nat.descFactorial_eq_prod_range, add_comm 1 s]; push_cast
    refine prod_congr rfl fun t ht => ?_
    rw [Nat.cast_sub (by have := mem_range.1 ht; omega)]; ring
  rw [e, h, e2, Nat.one_ascFactorial]; ring

/-! ### The comparison with the complete graph -/

/-- the matching numbers of the complete graph -/
noncomputable def kk (v i : ℕ) : ℝ := v.descFactorial (2 * i) / (2 ^ i * i.factorial)

/-- `D` for the means -/
noncomputable def D0 (n d i : ℕ) : ℝ :=
  Real.log (mu n d i / (d : ℝ) ^ i) - Real.log (kk (2 * n) i / (2 * (n : ℝ) - 1) ^ i)

lemma D0_step {n d i : ℕ} (hd : 3 ≤ d) (hi : i < n) : D0 n d (i + 1) - D0 n d i =
    -Real.log (1 - (i : ℝ) / (n * d)) + -Real.log (1 - 1 / (2 * ((n : ℝ) - i))) +
      Real.log ((2 * n - 1) / (2 * n)) := by
  have h3 := three_le (n := n) hd
  have hn : 0 < n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hNi : 0 < (n : ℝ) * d - i := by nlinarith
  have hni : 0 < (n : ℝ) - i := by linarith
  have h2 : 0 < 2 * ((n : ℝ) - i) - 1 := by linarith
  have h2n : 0 < 2 * (n : ℝ) - 1 := by linarith
  have m0 := mu_pos hd hi.le
  have m1 := mu_pos hd (show i + 1 ≤ n by omega)
  have k0 : ∀ j ≤ n, 0 < kk (2 * n) j := by
    intro j hj
    have : 0 < (2 * n).descFactorial (2 * j) := Nat.descFactorial_pos.2 (by omega)
    unfold kk; positivity
  -- the two ratios
  have r1 : mu n d (i + 1) = mu n d i * (((n : ℝ) - i) ^ 2 * d ^ 2 / ((i + 1) * (n * d - i))) := by
    have a : 0 < (n * d).descFactorial i := Nat.descFactorial_pos.2 (by omega)
    rw [mu, mu, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.factorial_succ,
      show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
    push_cast [Nat.cast_sub hi.le, Nat.cast_sub (show i ≤ n * d by omega)]
    field_simp
  have r2 : kk (2 * n) (i + 1) = kk (2 * n) i * (((n : ℝ) - i) * (2 * (n - i) - 1) / (i + 1)) := by
    rw [kk, kk, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.factorial_succ, pow_succ]
    push_cast [Nat.cast_sub (show 2 * i ≤ 2 * n by omega), Nat.cast_sub (show 2 * i + 1 ≤ 2 * n by omega)]
    field_simp; ring
  have hk0 := k0 i hi.le
  have hk1 := k0 (i + 1) hi
  rw [D0, D0]
  have e1 : Real.log (mu n d (i + 1) / (d : ℝ) ^ (i + 1)) - Real.log (mu n d i / (d : ℝ) ^ i) =
      Real.log (((n : ℝ) - i) ^ 2 * d / ((i + 1) * (n * d - i))) := by
    rw [← Real.log_div (by positivity) (by positivity), r1, pow_succ]
    congr 1; field_simp
    ring
  have e2 : Real.log (kk (2 * n) (i + 1) / (2 * (n : ℝ) - 1) ^ (i + 1)) -
      Real.log (kk (2 * n) i / (2 * (n : ℝ) - 1) ^ i) =
      Real.log (((n : ℝ) - i) * (2 * (n - i) - 1) / ((i + 1) * (2 * n - 1))) := by
    rw [← Real.log_div (by positivity) (by positivity), r2, pow_succ]
    have h2n' := h2n.ne'
    congr 1
    rw [div_div_div_eq, div_eq_div_iff (by positivity) (by positivity)]; field_simp
  have e3 : ∀ a b c e : ℝ, a - b - (c - e) = (a - c) - (b - e) := by intros; ring
  rw [e3, e1, e2, ← Real.log_div (by positivity) (by positivity), ← Real.log_inv, ← Real.log_inv,
    ← Real.log_mul, ← Real.log_mul]
  · congr 1
    have b1 : (1 : ℝ) - i / (n * d) = (n * d - i) / (n * d) := by field_simp
    have b2 : (1 : ℝ) - 1 / (2 * (n - i)) = (2 * (n - i) - 1) / (2 * (n - i)) := by field_simp
    rw [b1, b2]; field_simp
  all_goals
    have b1 : 0 < (1 : ℝ) - i / (n * d) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have b2 : 0 < (1 : ℝ) - 1 / (2 * (n - i)) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    positivity

lemma fwd_add (j : ℕ) (f g : ℕ → ℝ) : (fwdDiff 1)^[j] (fun i => f i + g i) 0 =
    (fwdDiff 1)^[j] f 0 + (fwdDiff 1)^[j] g 0 := by
  simp only [fwd_eq_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma fwd_congr {j : ℕ} {f g : ℕ → ℝ} (h : ∀ i ≤ j, f i = g i) :
    (fwdDiff 1)^[j] f 0 = (fwdDiff 1)^[j] g 0 := by
  simp only [fwd_eq_sum]
  exact sum_congr rfl fun k hk => by rw [h k (by have := mem_range.1 hk; omega)]

theorem D0_gain {n d m : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (n.choose m : ℝ) * (m - 2).factorial / (n * d : ℝ) ^ (m - 1) + 1 / (2 * m) ≤
      n.choose m * (fwdDiff 1)^[m] (D0 n d) 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  set j := j' + 1 with hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (fwdDiff 1)^[j + 1] (D0 n d) 0 =
      (fwdDiff 1)^[j] (fun i : ℕ => -Real.log (1 - (i : ℝ) / (n * d))) 0 +
        (fwdDiff 1)^[j] (fun i : ℕ => -Real.log (1 - 1 / (2 * ((n : ℝ) - i)))) 0 := by
    rw [Function.iterate_succ_apply, fwd_congr (g := fun i =>
      (-Real.log (1 - (i : ℝ) / (n * d)) + -Real.log (1 - 1 / (2 * ((n : ℝ) - i)))) +
        Real.log ((2 * n - 1) / (2 * n))) fun i hi => by
          rw [fwdDiff]; exact D0_step hd (by omega), fwd_add, fwd_add]
    have : (fwdDiff 1)^[j] (fun _ : ℕ => Real.log ((2 * (n : ℝ) - 1) / (2 * n))) 0 = 0 := by
      rw [hj, Function.iterate_succ_apply]
      have : fwdDiff 1 (fun _ : ℕ => Real.log ((2 * (n : ℝ) - 1) / (2 * n))) = fun _ => 0 := by
        ext; simp [fwdDiff]
      rw [this, fwd_eq_sum]; simp
    rw [this, add_zero]
  have hin : ∀ i ≤ n - 1, (i : ℝ) + 1 ≤ n := by
    intro i hi; exact_mod_cast (by omega : i + 1 ≤ n)
  -- first logarithm
  have h2 : ((j' ).factorial : ℝ) / (n * d : ℝ) ^ j ≤
      (fwdDiff 1)^[j] (fun i : ℕ => -Real.log (1 - (i : ℝ) / (n * d))) 0 := by
    refine le_trans (le_of_eq ?_) (neg_log_diff (n := n - 1) (x := fun i => (i : ℝ) / (n * d))
      (lin_am _ (by positivity)) (fun i hi => ?_) (show j ≤ n - 1 by omega) j')
    · have e : (fwdDiff 1)^[j] (fun i : ℕ => ((i : ℝ) / (n * d)) ^ (j' + 1) / ((j' : ℝ) + 1)) 0 =
          (fwdDiff 1)^[j] (fun i : ℕ => ((i : ℝ)) ^ j) 0 * (((n * d : ℝ) ^ j)⁻¹ / ((j' : ℝ) + 1)) := by
        simp only [fwd_eq_sum, sum_mul]
        exact sum_congr rfl fun _ _ => by rw [div_pow]; ring
      have e2 : (fwdDiff 1)^[j] (fun i : ℕ => ((i : ℝ)) ^ j) 0 = j.factorial := by
        have h := congrFun (fwdDiff_iter_eq_factorial (R := ℝ) (n := j)) 0
        have h' : (fwdDiff (1 : ℝ))^[j] (fun x : ℝ => x ^ j) 0 =
            (fwdDiff 1)^[j] (fun i : ℕ => ((i : ℝ)) ^ j) 0 := by
          rw [fwd_eq_sum, fwdDiff_iter_eq_sum_shift]
          exact sum_congr rfl fun k _ => by simp
        rw [← h', h]; simp
      rw [e, e2, hj, Nat.factorial_succ]; push_cast; field_simp
    · have := hin i hi
      rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]; nlinarith
  -- second logarithm
  have h3 : (j.factorial : ℝ) / (2 * n.descFactorial (j + 1)) ≤
      (fwdDiff 1)^[j] (fun i : ℕ => -Real.log (1 - 1 / (2 * ((n : ℝ) - i)))) 0 := by
    rw [← inv_diff (show j < n by omega)]
    refine le_trans (le_of_eq ?_) (neg_log_diff (n := n - 1)
      (x := fun i => 1 / (2 * ((n : ℝ) - i))) (nnorm_of_nonneg fun k hk => ?_) (fun i hi => ?_)
      (show j ≤ n - 1 by omega) 0)
    · exact fwd_congr fun i _ => by simp
    · rw [ncoef, inv_diff (by omega)]; positivity
    · have := hin i hi
      have h0 : 0 < (n : ℝ) - i := by linarith
      rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]; linarith
  rw [h1, mul_add]
  refine add_le_add ?_ ?_
  · rw [show j + 1 - 2 = j' by omega, show j + 1 - 1 = j by omega, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
    have a : (n.descFactorial (j + 1) : ℝ) = (j + 1).factorial * n.choose (j + 1) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n (j + 1)
    have b : (n.choose (j + 1) : ℝ) ≠ 0 := by
      have := Nat.choose_pos hmn; positivity
    rw [a, Nat.factorial_succ j]; push_cast; field_simp

/-- the gain beats an exponentially small error -/
theorem gain_beats {d : ℕ} (hd : 3 ≤ d) {R K : ℝ} (hR : 1 < R) (hK : 0 < K) : ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, 2 ≤ m → m ≤ n → K / R ^ m < n.choose m * (fwdDiff 1)^[m] (D0 n d) 0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  -- large orders
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m ≥ M, 2 ≤ m → K / R ^ m < 1 / (2 * m) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := R⁻¹)
      (by rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hR)
    have h2 := h1.eventually_lt_const (show (0 : ℝ) < 1 / (2 * K) by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.1 h2
    refine ⟨M, fun m hm h2m => ?_⟩
    have h3 := hM m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [pow_one, inv_pow] at h3
    have hRm : 0 < R ^ m := by positivity
    rw [lt_div_iff₀ (by positivity)] at h3 ⊢
    calc K / R ^ m * (2 * m) = m * (R ^ m)⁻¹ * (2 * K) := by ring
      _ < 1 := h3
  -- small orders
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ m ∈ range M, 2 ≤ m →
      K / R ^ m < (n.choose m : ℝ) * (m - 2).factorial / (n * d : ℝ) ^ (m - 1) := by
    rw [Filter.eventually_all_finset]
    intro m _
    by_cases h2 : 2 ≤ m
    swap
    · exact Eventually.of_forall fun _ h => absurd h h2
    have h3 := tendsto_choose_div m tendsto_id
    have h4 : Tendsto (fun n : ℕ => (n.choose m : ℝ) / (n : ℝ) ^ m * ((m - 2).factorial /
        (d : ℝ) ^ (m - 1)) * n) atTop atTop := by
      refine Tendsto.pos_mul_atTop ?_ (h3.mul_const _) tendsto_natCast_atTop_atTop
      positivity
    filter_upwards [h4.eventually_gt_atTop (K / R ^ m), eventually_gt_atTop 0] with n hn hn0 _
    have : (n : ℝ) ≠ 0 := by positivity
    refine hn.trans_le (le_of_eq ?_)
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, mul_pow, pow_succ (n : ℝ) j]; field_simp
  filter_upwards [hsmall] with n hn m h2 hmn
  refine lt_of_lt_of_le ?_ (D0_gain hd h2 hmn)
  rcases Nat.lt_or_ge m M with h | h
  · have := hn m (mem_range.2 h) h2
    have : (0 : ℝ) < 1 / (2 * m) := by
      have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      positivity
    linarith
  · have := hM m h h2
    have : 0 ≤ (n.choose m : ℝ) * (m - 2).factorial / (n * d : ℝ) ^ (m - 1) := by positivity
    linarith

/-- differences at `i` from differences at `0` -/
lemma fwd_shift (f : ℕ → ℝ) (k i : ℕ) : (fwdDiff 1)^[k] f i =
    ∑ j ∈ range (i + 1), (i.choose j : ℝ) * (fwdDiff 1)^[k + j] f 0 := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) ((fwdDiff 1)^[k] f) i 0
  simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  rw [← Function.iterate_add_apply, add_comm]

/-- The deterministic conclusion. -/
theorem positive_of_norm {d : ℕ} (hd : 3 ≤ d) {R K : ℝ} (hR : 1 < R) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ (w D : ℕ → ℝ), nnorm n R w ≤ K → w 0 = 0 → w 1 = 0 →
      (∀ i ≤ n, D i = D0 n d i + w i) → (∀ k i : ℕ, i + k ≤ n → 0 ≤ (fwdDiff 1)^[k] D i) ∧
        (∀ k i : ℕ, 2 ≤ k → i + k ≤ n → 0 < (fwdDiff 1)^[k] D i) := by
  filter_upwards [gain_beats hd hR hK, eventually_ge_atTop 1] with n hn hn1 w D hw w0 w1 hD
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h2n : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have d0 : D0 n d 0 = 0 := by simp [D0, mu, kk]
  have d1 : D0 n d 1 = 0 := by
    have e1 : mu n d 1 / (d : ℝ) ^ 1 = n := by simp [mu]; field_simp
    have e2 : kk (2 * n) 1 / (2 * (n : ℝ) - 1) ^ 1 = n := by
      rw [kk, show 2 * 1 = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
      push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega)]
      simp; field_simp
    rw [D0, e1, e2, sub_self]
  -- differences at zero
  have pos : ∀ m, 2 ≤ m → m ≤ n → 0 < (fwdDiff 1)^[m] D 0 := by
    intro m h2 hm
    have h1 : (fwdDiff 1)^[m] D 0 = (fwdDiff 1)^[m] (D0 n d) 0 + (fwdDiff 1)^[m] w 0 := by
      rw [← fwd_add]; exact fwd_congr fun i hi => hD i (hi.trans hm)
    have h3 := (ncoef_le (by linarith : 0 < R) w hm).trans
      (div_le_div_of_nonneg_right hw (by positivity : (0 : ℝ) ≤ R ^ m))
    have h4 := hn m h2 hm
    have h5 := (abs_le.1 h3).1
    rw [ncoef] at h5
    have h6 : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hm
    have h7 : 0 < (n.choose m : ℝ) * (fwdDiff 1)^[m] D 0 := by rw [h1, mul_add]; linarith
    exact (mul_pos_iff_of_pos_left h6).1 h7
  have nonneg : ∀ m ≤ n, 0 ≤ (fwdDiff 1)^[m] D 0 := by
    intro m hm
    rcases Nat.lt_or_ge m 2 with h | h
    · have z0 : D 0 = 0 := by rw [hD 0 (by omega), d0, w0, add_zero]
      have z1 : D 1 = 0 := by rw [hD 1 hn1, d1, w1, add_zero]
      interval_cases m
      · simp [z0]
      · simp [fwdDiff, z0, z1]
    · exact (pos m h hm).le
  constructor
  · intro k i hik
    rw [fwd_shift]
    refine sum_nonneg fun j hj => mul_nonneg (by positivity) (nonneg _ ?_)
    have := mem_range.1 hj; omega
  · intro k i hk hik
    rw [fwd_shift]
    refine sum_pos' (fun j hj => mul_nonneg (by positivity) (nonneg _ ?_)) ⟨0, by simp, ?_⟩
    · have := mem_range.1 hj; omega
    · simpa using pos k hk (by omega)

end MatchingPositivity
