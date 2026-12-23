module

public import MatchingPositivity.Connected

/-! # Virial positivity for bipartite graphs -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

variable {n d : ℕ}

noncomputable def nl (x : ℝ) (i : ℕ) : ℝ := -Real.log (1 - (i : ℝ) / x)

/-- the coefficients for `n d` are at most half of those for `n` -/
lemma nl_half (hd : 3 ≤ d) (hn : 0 < n) {j : ℕ} (hj : j < n) :
    (fwdDiff 1)^[j] (nl (n * d)) 0 ≤ 1 / 2 * (fwdDiff 1)^[j] (nl n) 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : ∀ N : ℝ, (n : ℝ) ≤ N → HasSum (fun m : ℕ =>
      (fwdDiff 1)^[j] (fun i : ℕ => ((i : ℝ) / N) ^ (m + 1) / ((m : ℝ) + 1)) 0)
      ((fwdDiff 1)^[j] (nl N) 0) := by
    intro N hN
    simp only [fwd_eq_sum]
    refine hasSum_sum fun k hk => HasSum.mul_left _ ?_
    refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by have := mem_range.1 hk; omega : k + 1 ≤ n)
    rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith)), div_lt_one (by linarith)]; linarith
  refine hasSum_le (fun m => ?_) (hs (n * d) (by nlinarith)) ((hs n le_rfl).mul_left (1 / 2))
  have h1 := diff_nonneg_of (pow_am (lin_am (n - 1) hn') (m + 1)) (show j ≤ n - 1 by omega)
  have e : ∀ N : ℝ, (fwdDiff 1)^[j] (fun i : ℕ => ((i : ℝ) / N) ^ (m + 1) / ((m : ℝ) + 1)) 0 =
      (fwdDiff 1)^[j] (fun i : ℕ => ((i : ℝ) / N) ^ (m + 1)) 0 / ((m : ℝ) + 1) := by
    intro N
    simp only [fwd_eq_sum, sum_div]; exact sum_congr rfl fun _ _ => by ring
  have e2 : (fwdDiff 1)^[j] (fun i : ℕ => ((i : ℝ) / (n * d)) ^ (m + 1)) 0 =
      (1 / (d : ℝ)) ^ (m + 1) * (fwdDiff 1)^[j] (fun i : ℕ => ((i : ℝ) / n) ^ (m + 1)) 0 := by
    simp only [fwd_eq_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have : (k : ℝ) / (n * d) = 1 / d * (k / n) := by field_simp
    rw [this, mul_pow]; ring
  rw [e, e, e2, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h1) (by positivity)
  have h2 : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  calc _ ≤ (1 / (2 : ℝ)) ^ (m + 1) := pow_le_pow_left₀ (by positivity) h2 _
    _ ≤ (1 / (2 : ℝ)) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := pow_one _

lemma nl_lower {j : ℕ} (hj : j + 1 < n) :
    (j.factorial : ℝ) / n.descFactorial (j + 1) ≤ (fwdDiff 1)^[j + 1] (nl n) 0 := by
  have hin : ∀ i ≤ n - 2, (i : ℝ) + 2 ≤ n := by
    intro i hi; exact_mod_cast (by omega : i + 2 ≤ n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Function.iterate_succ_apply, fwd_congr (g := fun i : ℕ => -Real.log (1 - 1 / ((n : ℝ) - i)))]
  · refine le_trans (le_of_eq ?_) (neg_log_diff (n := n - 2)
      (x := fun i => 1 / ((n : ℝ) - i)) (nnorm_of_nonneg fun k hk => ?_) (fun i hi => ?_)
      (show j ≤ n - 2 by omega) 0)
    · have h := inv_diff (n := n) (s := j) (by omega)
      have e : (fwdDiff 1)^[j] (fun i : ℕ => (1 / ((n : ℝ) - i)) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1)) 0 =
          2 * (fwdDiff 1)^[j] (fun i : ℕ => 1 / (2 * ((n : ℝ) - i))) 0 := by
        simp only [fwd_eq_sum, mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have : (n : ℝ) - k ≠ 0 := by
          have := hin k (by have := mem_range.1 hk; omega); linarith
        simp; field_simp
      rw [e, h]; field_simp
    · have h := inv_diff (n := n) (s := k) (by omega)
      have e : (fwdDiff 1)^[k] (fun i : ℕ => 1 / ((n : ℝ) - i)) 0 =
          2 * (fwdDiff 1)^[k] (fun i : ℕ => 1 / (2 * ((n : ℝ) - i))) 0 := by
        simp only [fwd_eq_sum, mul_sum]
        refine sum_congr rfl fun l hl => ?_
        have : (n : ℝ) - l ≠ 0 := by
          have := hin l (by have := mem_range.1 hl; omega); linarith
        field_simp
      rw [ncoef, e, h]; positivity
    · have := hin i hi
      have h0 : 0 < (n : ℝ) - i := by linarith
      rw [abs_of_nonneg (by positivity), div_lt_one h0]; linarith
  · intro i hi
    have h2 : (i : ℝ) + 2 ≤ n := hin i (by omega)
    have h0 : 0 < (n : ℝ) - i := by linarith
    have h1 : 0 < (n : ℝ) - i - 1 := by linarith
    have a1 : (1 : ℝ) - ((i + 1 : ℕ) : ℝ) / n = (n - i - 1) / n := by push_cast; field_simp; ring
    have a2 : (1 : ℝ) - (i : ℝ) / n = (n - i) / n := by field_simp
    have a3 : (1 : ℝ) - 1 / ((n : ℝ) - i) = (n - i - 1) / (n - i) := by field_simp
    rw [fwdDiff, nl, nl, a1, a2, a3, Real.log_div h1.ne' hn'.ne', Real.log_div h0.ne' hn'.ne',
      Real.log_div h1.ne' h0.ne']; ring

/-- `U - J` for the means -/
noncomputable def S0 (n d i : ℕ) : ℝ :=
  -Real.log (i.factorial * mu n d i) - Real.log ((n - i).factorial)

lemma S0_step (hd : 3 ≤ d) {i : ℕ} (hi : i < n) : S0 n d (i + 1) - S0 n d i =
    (nl n i + (-1) * nl (n * d) i) + Real.log (n * d / (n * d ^ 2)) := by
  have h3 := three_le (n := n) hd
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd0 : (0 : ℝ) < d := by positivity
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hni : 0 < (n : ℝ) - i := by linarith
  have hNi : 0 < (n : ℝ) * d - i := by
    have : (i : ℝ) + 1 ≤ n * d := by exact_mod_cast (by omega : i + 1 ≤ n * d)
    linarith
  have m0 := mu_pos hd hi.le
  have r1 : mu n d (i + 1) = mu n d i * (((n : ℝ) - i) ^ 2 * d ^ 2 / ((i + 1) * (n * d - i))) := by
    have a : 0 < (n * d).descFactorial i := Nat.descFactorial_pos.2 (by omega)
    rw [mu, mu, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.factorial_succ,
      show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
    push_cast [Nat.cast_sub hi.le, Nat.cast_sub (show i ≤ n * d by omega)]
    field_simp
  have f1 : ((n - i).factorial : ℝ) = (n - i) * (n - (i + 1)).factorial := by
    rw [show n - i = (n - (i + 1)) + 1 by omega, Nat.factorial_succ]
    push_cast [Nat.cast_sub (show i + 1 ≤ n by omega)]; ring
  have f2 : (((i + 1).factorial : ℕ) : ℝ) = (i + 1) * i.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have b1 : (1 : ℝ) - i / n = (n - i) / n := by field_simp
  have b2 : (1 : ℝ) - i / (n * d) = (n * d - i) / (n * d) := by field_simp
  have e1 : ((i + 1).factorial : ℝ) * mu n d (i + 1) =
      (i.factorial * mu n d i) * (((n : ℝ) - i) ^ 2 * d ^ 2 / (n * d - i)) := by
    rw [r1, f2]; field_simp
  rw [S0, S0, e1, f1, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hni.ne' (by positivity), nl, nl, b1, b2, Real.log_div (by positivity) hNi.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_div hni.ne' hn.ne',
    Real.log_div hNi.ne' (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul hn.ne' hd0.ne', Real.log_mul (pow_pos hni 2).ne' (pow_pos hd0 2).ne',
    Real.log_mul hn.ne' (pow_pos hd0 2).ne', Real.log_pow, Real.log_pow]
  push_cast; ring

lemma fwd_const (j : ℕ) (c : ℝ) : (fwdDiff 1)^[j + 1] (fun _ : ℕ => c) 0 = 0 := by
  rw [Function.iterate_succ_apply]
  have : fwdDiff 1 (fun _ : ℕ => c) = fun _ => 0 := by ext; simp [fwdDiff]
  rw [this, fwd_eq_sum]; simp

lemma fwd_smul (j : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    (fwdDiff 1)^[j] (fun i => c * f i) 0 = c * (fwdDiff 1)^[j] f 0 := by
  simp only [fwd_eq_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem S0_gain (hd : 3 ≤ d) {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ((n : ℝ) - m + 1) / (2 * (m * (m - 1))) ≤ n.choose m * (fwdDiff 1)^[m] (S0 n d) 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 + 1 := ⟨m - 2, by omega⟩
  have h1 : (fwdDiff 1)^[j + 1 + 1] (S0 n d) 0 =
      (fwdDiff 1)^[j + 1] (nl n) 0 + -1 * (fwdDiff 1)^[j + 1] (nl (n * d)) 0 := by
    rw [Function.iterate_succ_apply, fwd_congr (g := fun i =>
      (nl n i + (-1) * nl (n * d) i) + Real.log (n * d / (n * d ^ 2))) fun i hi => by
        rw [fwdDiff]; exact S0_step hd (by omega), fwd_add, fwd_add, fwd_const, fwd_smul, add_zero]
  have h2 := nl_half (n := n) hd (by omega) (show j + 1 < n by omega)
  have h3 := nl_lower (n := n) (j := j) (by omega)
  have h4 : 1 / 2 * ((j.factorial : ℝ) / n.descFactorial (j + 1)) ≤
      (fwdDiff 1)^[j + 1 + 1] (S0 n d) 0 := by rw [h1]; linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (by positivity))
  have a : (n.descFactorial (j + 1 + 1) : ℝ) = (j + 1 + 1).factorial * n.choose (j + 1 + 1) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n (j + 1 + 1)
  have b : (n.descFactorial (j + 1 + 1) : ℝ) = ((n : ℝ) - (j + 1)) * n.descFactorial (j + 1) := by
    rw [Nat.descFactorial_succ]; push_cast [Nat.cast_sub (show j + 1 ≤ n by omega)]; ring
  have c : (0 : ℝ) < n.descFactorial (j + 1) := by
    exact_mod_cast Nat.descFactorial_pos.2 (show j + 1 ≤ n by omega)
  have e : (n.choose (j + 1 + 1) : ℝ) = ((n : ℝ) - (j + 1)) * n.descFactorial (j + 1) /
      ((j + 1 + 1) * ((j + 1) * j.factorial)) := by
    rw [eq_div_iff (by positivity), ← b, a, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [e]; push_cast; field_simp; ring

theorem S0_beats (hd : 3 ≤ d) {R K : ℝ} (hR : 1 < R) (hK : 0 < K) : ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, 2 ≤ m → m ≤ n → K / R ^ m < n.choose m * (fwdDiff 1)^[m] (S0 n d) 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m ≥ M, 2 ≤ m → K / R ^ m < 1 / (2 * (m : ℝ) ^ 2) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := R⁻¹)
      (by rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hR)
    have h2 := h1.eventually_lt_const (show (0 : ℝ) < 1 / (2 * K) by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.1 h2
    refine ⟨M, fun m hm h2m => ?_⟩
    have h3 := hM m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [inv_pow] at h3
    have hRm : 0 < R ^ m := by positivity
    rw [lt_div_iff₀ (by positivity)] at h3 ⊢
    calc K / R ^ m * (2 * (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (R ^ m)⁻¹ * (2 * K) := by ring
      _ < 1 := h3
  have hbig : ∀ᶠ n : ℕ in atTop, (M : ℝ) + K * (2 * M ^ 2) < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hbig] with n hn m h2 hmn
  refine lt_of_lt_of_le ?_ (S0_gain hd h2 hmn)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h2
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hq : 0 < (m : ℝ) * (m - 1) := by nlinarith
  rcases Nat.lt_or_ge m M with h | h
  · have hmM : (m : ℝ) ≤ M := by exact_mod_cast h.le
    have h5 : K / R ^ m ≤ K := div_le_self hK.le (one_le_pow₀ hR.le)
    refine h5.trans_lt ?_
    rw [lt_div_iff₀ (by positivity)]
    have h6 : (m : ℝ) * (m - 1) ≤ M ^ 2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 hK.le
    nlinarith
  · refine (hM m h h2).trans_le ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- `J(i) = log ((n - i)!)` has positive differences of order at least two -/
lemma J_pos {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    0 < (fwdDiff 1)^[m] (fun i => Real.log ((n - i).factorial)) 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 + 1 := ⟨m - 2, by omega⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (fwdDiff 1)^[j + 1 + 1] (fun i => Real.log ((n - i).factorial)) 0 =
      (fwdDiff 1)^[j + 1] (nl n) 0 := by
    rw [Function.iterate_succ_apply, fwd_congr (g := fun i => nl n i + -Real.log n) fun i hi => ?_,
      fwd_add, fwd_const, add_zero]
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i + 1 ≤ n)
    have hni : 0 < (n : ℝ) - i := by linarith
    have f1 : ((n - i).factorial : ℝ) = (n - i) * (n - (i + 1)).factorial := by
      rw [show n - i = (n - (i + 1)) + 1 by omega, Nat.factorial_succ]
      push_cast [Nat.cast_sub (show i + 1 ≤ n by omega)]; ring
    have b1 : (1 : ℝ) - i / n = (n - i) / n := by field_simp
    rw [fwdDiff, f1, Real.log_mul hni.ne' (by positivity), nl, b1, Real.log_div hni.ne' hn.ne']; ring
  rw [h1]
  refine lt_of_lt_of_le ?_ (nl_lower (n := n) (j := j) (by omega))
  have := Nat.descFactorial_pos.2 (show j + 1 ≤ n by omega)
  positivity

/-- differences at `i` are positive if those at `0` are -/
lemma pos_shift {f : ℕ → ℝ} (h : ∀ m, 2 ≤ m → m ≤ n → 0 < (fwdDiff 1)^[m] f 0) {k i : ℕ}
    (hk : 2 ≤ k) (hik : i + k ≤ n) : 0 < (fwdDiff 1)^[k] f i := by
  rw [fwd_shift]
  refine sum_pos' (fun j hj => mul_nonneg (by positivity) (h _ (by omega) ?_).le) ⟨0, by simp, ?_⟩
  · have := mem_range.1 hj; omega
  · simpa using h k hk (by omega)

theorem virial_of_config (hd : 3 ≤ d) {R K : ℝ} (hR : 1 < R) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ π : Equiv.Perm (Pt n d), Simple π → failK R K π = 0 →
      (∀ i ≤ n, 0 < matchingNumber (Gr π) i) ∧ ∀ k i : ℕ, 2 ≤ k → i + k ≤ n →
        0 < (fwdDiff 1)^[k] (virialU (Gr π)) i ∧ 0 < (fwdDiff 1)^[k] (strongU (Gr π)) i := by
  filter_upwards [S0_beats hd hR hK] with n hn π hs hf
  have hf' : (∀ i ≤ n, 0 < W π i) ∧ nnorm n R (fun i => Real.log (W π i)) ≤ K := by
    by_contra h
    rw [failK, if_neg h] at hf; exact one_ne_zero hf
  obtain ⟨hW, hnorm⟩ := hf'
  have hhalf : Fintype.card (Fin n ⊕ Fin n) / 2 = n := by simp; omega
  have hpos : ∀ i ≤ n, 0 < matchingNumber (Gr π) i := by
    intro i hi
    rw [matchingNumber_Gr hs]
    have := hW i hi
    rw [W, div_pos_iff_of_pos_right (mu_pos hd hi)] at this
    exact_mod_cast this
  have hU : ∀ i ≤ n, virialU (Gr π) i - Real.log ((n - i).factorial) =
      S0 n d i + (-1) * Real.log (W π i) := by
    intro i hi
    have hmu := mu_pos hd hi
    have e1 : (mc π i : ℝ) = mu n d i * W π i := by rw [W]; field_simp
    rw [virialU, matchingNumber_Gr hs, S0, e1, ← mul_assoc,
      Real.log_mul (by positivity) (hW i hi).ne']; ring
  have strong : ∀ m, 2 ≤ m → m ≤ n →
      0 < (fwdDiff 1)^[m] (fun i => virialU (Gr π) i - Real.log ((n - i).factorial)) 0 := by
    intro m h2 hm
    rw [fwd_congr fun i hi => hU i (hi.trans hm), fwd_add, fwd_smul]
    have h3 := (ncoef_le (by linarith : 0 < R) (fun i => Real.log (W π i)) hm).trans
      (div_le_div_of_nonneg_right hnorm (by positivity : (0 : ℝ) ≤ R ^ m))
    have h4 := hn m h2 hm
    have h5 := (abs_le.1 h3).2
    rw [ncoef] at h5
    have h6 : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hm
    refine (mul_pos_iff_of_pos_left h6).1 ?_
    rw [mul_add]; linarith
  have weak : ∀ m, 2 ≤ m → m ≤ n → 0 < (fwdDiff 1)^[m] (virialU (Gr π)) 0 := by
    intro m h2 hm
    have e : (fwdDiff 1)^[m] (virialU (Gr π)) 0 =
        (fwdDiff 1)^[m] (fun i => virialU (Gr π) i - Real.log ((n - i).factorial)) 0 +
          (fwdDiff 1)^[m] (fun i => Real.log ((n - i).factorial)) 0 := by
      rw [← fwd_add]; exact fwd_congr fun i _ => by ring
    rw [e]; exact add_pos (strong m h2 hm) (J_pos h2 hm)
  refine ⟨hpos, fun k i hk hik => ⟨pos_shift weak hk hik, ?_⟩⟩
  have e : strongU (Gr π) = fun i => virialU (Gr π) i - Real.log ((n - i).factorial) := by
    funext i; rw [strongU, hhalf]
  rw [e]; exact pos_shift strong hk hik

/-- frequency tending to zero for given parts, from the configurations -/
theorem freq_of_config (hd : 3 ≤ d) (P : ∀ n, SimpleGraph (Fin n ⊕ Fin n) → Prop)
    (h : ∀ R K : ℝ, 1 < R → 0 < K → ∀ᶠ n : ℕ in atTop, ∀ π : Equiv.Perm (Pt n d), Simple π →
      failK R K π = 0 → P n (Gr π)) :
    Tendsto (fun n : ℕ => ({G ∈ biregular n d | ¬ P n G}.ncard : ℝ) / (biregular n d).ncard)
      atTop (𝓝 0) := by
  classical
  obtain ⟨R, hR, hK⟩ := log_tight hd
  obtain ⟨c, hc, hsimple⟩ := simple_lower hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK0, hfail⟩ := hK (c * (ε / 2)) (by positivity)
  rw [← eventually_atTop]
  filter_upwards [hfail, hsimple, h R K hR hK0] with n h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  set F := (n * d).factorial with hF
  have hF0 : (0 : ℝ) < F := by positivity
  set T := (d.factorial ^ n) ^ 2 with hT
  have hT0 : (0 : ℝ) < T := by positivity
  have c1 := card_through (n := n) (d := d) (fun _ => True)
  have c2 := card_through (n := n) (d := d) (fun G => ¬ P n G)
  have a1 : avg (n := n) (d := d) (fun π => if Simple π then 1 else 0) =
      (biregular n d).ncard * T / F := by
    have : {G ∈ biregular n d | True} = biregular n d := by ext; simp
    rw [this] at c1
    rw [avg, sum_boole]
    congr 1
    simp only [and_true] at c1
    exact_mod_cast c1
  have a2 : ({G ∈ biregular n d | ¬ P n G}.ncard : ℝ) * T / F ≤ avg (n := n) (d := d) (failK R K) := by
    have : ({G ∈ biregular n d | ¬ P n G}.ncard : ℝ) * T =
        ∑ π : Equiv.Perm (Pt n d), if Simple π ∧ ¬ P n (Gr π) then (1 : ℝ) else 0 := by
      rw [sum_boole, ← Nat.cast_mul, hT, ← c2]; congr!
    rw [this, avg]
    refine div_le_div_of_nonneg_right (sum_le_sum fun π _ => ?_) hF0.le
    split_ifs with h
    · unfold failK
      split_ifs with h'
      · exact absurd (h3 π h.1 (by rw [failK, if_pos h'])) h.2
      · exact le_rfl
    · unfold failK; split_ifs <;> norm_num
  rw [a1] at h2
  have hB : 0 < ((biregular n d).ncard : ℝ) := by
    by_contra h
    have : ((biregular n d).ncard : ℝ) = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [this] at h2; simp at h2; linarith
  rw [div_lt_iff₀ hB]
  have h4 := a2.trans h1
  rw [div_le_iff₀ hF0] at h4
  rw [le_div_iff₀ hF0] at h2
  have h5 : ({G ∈ biregular n d | ¬ P n G}.ncard : ℝ) * T ≤
      (ε / 2 * (biregular n d).ncard) * T := by
    calc _ ≤ c * (ε / 2) * F := h4
      _ = (ε / 2) * (c * F) := by ring
      _ ≤ (ε / 2) * ((biregular n d).ncard * T) := by gcongr
      _ = _ := by ring
  have h6 := le_of_mul_le_mul_right h5 hT0
  have : 0 < ε * ((biregular n d).ncard : ℝ) := by positivity
  linarith

lemma virialU_iso {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : virialU G = virialU G' := by
  funext i; rw [virialU, virialU, matchingNumber_iso e]

end MatchingPositivity
