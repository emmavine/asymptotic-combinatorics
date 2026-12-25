module

public import HyperTours.Prob.LevelEstimate

/-!
# Lemma 5.3, the prices
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace HyperTours

open Cyc

variable {d : ℕ}

/-- The dyadic decomposition of one edge. -/
lemma pointwise {P : Params} {R : Finset (Sym2 (Cube d))} {ψ : Sym2 (Cube d) → ℝ}
    (hψ : IsFlow P d R ψ) (hd : 1 ≤ d) (f : Cube d → ℝ) (D : Ed d → ℝ) (H T : ℝ) (K : ℕ)
    (hH : 0 < H) (hD : ∀ e, 0 ≤ D e ∧ D e ≤ T / 2) (hK : T < H * 2 ^ K) (e : Ed d)
    (he : e ∈ ordE R) :
    ψ e.ed * (if H ≤ gdiff f e then gdiff f e else 0)
      ≤ (2 + 2 * P.J) / d * (2 * max (gdiff f e - D e) 0
        + ∑ k ∈ range K, if H * 2 ^ k ≤ gdiff f e then 2 * (H * 2 ^ k) else 0) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  set M : ℝ := (2 + 2 * P.J) / d with hM
  have hM0 : 0 ≤ M := div_nonneg (by positivity) hd0.le
  have heR : e.ed ∉ R := (mem_filter.1 he).2
  have hψ1 := (hψ.bounds e.ed (ed_mem e) heR).2
  set g := gdiff f e with hg
  have hS0 : ∀ k ∈ range K, 0 ≤ if H * 2 ^ k ≤ g then 2 * (H * 2 ^ k) else 0 := by
    intro k _
    split_ifs
    exacts [by positivity, le_rfl]
  have key : (if H ≤ g then g else 0) ≤ 2 * max (g - D e) 0
      + ∑ k ∈ range K, if H * 2 ^ k ≤ g then 2 * (H * 2 ^ k) else 0 := by
    split_ifs with h
    swap
    · exact add_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (sum_nonneg hS0)
    by_cases hgT : T < g
    · have h1 := (hD e).2
      have h2 := le_max_left (g - D e) 0
      have h3 := sum_nonneg hS0
      linarith
    · have hex : ∃ k, g < H * 2 ^ k := ⟨K, lt_of_le_of_lt (not_lt.1 hgT) hK⟩
      classical
      set k0 := Nat.find hex with hk0
      have h1 : g < H * 2 ^ k0 := Nat.find_spec hex
      have h2 : k0 ≠ 0 := by
        intro h0
        rw [h0, pow_zero, mul_one] at h1
        exact absurd h (not_le.2 h1)
      have h3 : H * 2 ^ (k0 - 1) ≤ g :=
        not_lt.1 (Nat.find_min hex (show k0 - 1 < k0 by omega))
      have h4 : k0 ≤ K := Nat.find_min' hex (lt_of_le_of_lt (not_lt.1 hgT) hK)
      have h5 := single_le_sum hS0 (mem_range.2 (show k0 - 1 < K by omega))
      rw [ite_eq_left h3] at h5
      have h6 : (2:ℝ) ^ k0 = 2 * 2 ^ (k0 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h7 := le_max_right (g - D e) 0
      rw [h6] at h1
      linarith
  have h0 : 0 ≤ if H ≤ g then g else 0 := by
    split_ifs with h
    exacts [hH.le.trans h, le_rfl]
  exact mul_le_mul hψ1 key h0 hM0
/-- The bound for one level, under the level inequality. -/
lemma level_term {Cl σ B H T n t : ℝ} {κ d : ℕ} {k : ℕ} (hCl : 0 ≤ Cl) (hσ : 0 < σ)
    (hB : 0 < B) (hH : 1 ≤ H) (ht : t = H * 2 ^ k) (htT : t ≤ T) (hd : 3 ≤ d)
    (hn : n ≤ Lam Cl σ B t κ d) :
    n * t ≤ Cl * (2 ^ d / 2) * d *
      (B * Real.log (Real.exp 1 + H / B) * (H ^ (-σ)) * ((k + 1) * ((2:ℝ) ^ (-σ)) ^ k)
        + (B * Real.log (Real.exp 1 + H / B) * (k + 1) / d
          + 2 * T * ((d:ℝ) ^ (-(κ:ℝ)) * Real.log d))) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h2k : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hH0 : 0 < H := one_pos.trans_le hH
  have ht1 : 1 ≤ t := ht ▸ one_le_mul_of_one_le_of_one_le hH h2k
  have ht0 : 0 < t := one_pos.trans_le ht1
  set δ : ℝ := (d:ℝ) ^ (-(κ:ℝ)) * Real.log d with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg (Real.rpow_nonneg hd0.le _) (Real.log_natCast_nonneg _)
  set ℓt : ℝ := Real.log (Real.exp 1 + t / B) with hℓt
  set ℓ0 : ℝ := Real.log (Real.exp 1 + H / B) with hℓ0
  have he1 := Real.add_one_le_exp 1
  have hℓ01 : 1 ≤ ℓ0 := by
    have h : Real.exp 1 ≤ Real.exp 1 + H / B := by
      have := div_nonneg hH0.le hB.le; linarith
    rw [hℓ0, Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le h)]; exact h
  have hℓt0 : 0 ≤ ℓt := Real.log_nonneg (by
    have := div_nonneg ht0.le hB.le; linarith)
  have hℓ : ℓt ≤ ℓ0 * (k + 1) := by
    have h1 : Real.exp 1 + t / B ≤ (Real.exp 1 + H / B) * 2 ^ k := by
      rw [ht, add_mul, div_mul_eq_mul_div]
      exact add_le_add (le_mul_of_one_le_right (Real.exp_pos 1).le h2k) le_rfl
    have h0 : 0 < Real.exp 1 + t / B := by
      have := div_nonneg ht0.le hB.le; linarith
    have h3 : 0 < Real.exp 1 + H / B := by
      have := div_nonneg hH0.le hB.le; linarith
    have h2 := Real.log_le_log h0 h1
    rw [Real.log_mul h3.ne' (by positivity), Real.log_pow, ← hℓ0, ← hℓt] at h2
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have h5 := mul_le_mul_of_nonneg_left (h4.trans hℓ01) (Nat.cast_nonneg (α := ℝ) k)
    linear_combination h2 + h5
  set μ : ℝ := min (t ^ σ) d with hμ
  have htσ0 : 0 < t ^ σ := Real.rpow_pos_of_pos ht0 _
  have hμ0 : 0 < μ := lt_min htσ0 hd0
  have hinv : μ⁻¹ ≤ (t ^ σ)⁻¹ + (d:ℝ)⁻¹ := by
    have h1 := inv_nonneg.2 htσ0.le
    have h2 := inv_nonneg.2 hd0.le
    rcases min_choice (t ^ σ) (d:ℝ) with h | h <;> rw [hμ, h] <;> linarith
  have htσ : (t ^ σ)⁻¹ = H ^ (-σ) * ((2:ℝ) ^ (-σ)) ^ k := by
    rw [ht, Real.mul_rpow hH0.le (by positivity), mul_inv, Real.rpow_neg hH0.le,
      Real.rpow_neg zero_le_two, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      mul_comm (k:ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have h1 : (t ^ σ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow ht1 hσ.le)
  have h2 : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have h3 : n * t ≤ Cl * (2 ^ d / 2) * d * ((B * ℓt + t * δ) * μ⁻¹) := by
    refine (mul_le_mul_of_nonneg_right hn ht0.le).trans_eq ?_
    unfold Lam
    rw [← hℓt, ← hδ, ← hμ]
    field_simp
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h4 : B * ℓt * μ⁻¹ ≤ B * (ℓ0 * (k + 1)) * ((t ^ σ)⁻¹ + (d:ℝ)⁻¹) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hℓ hB.le) hinv (inv_nonneg.2 hμ0.le)
      (mul_nonneg hB.le (mul_nonneg (zero_le_one.trans hℓ01) (by positivity)))
  have h5 : t * δ * μ⁻¹ ≤ 2 * T * δ := by
    have h6 : μ⁻¹ ≤ 2 := by linarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_right htT hδ0) h6 (inv_nonneg.2 hμ0.le)
      (mul_nonneg (ht0.le.trans htT) hδ0)).trans_eq ?_
    ring
  rw [add_mul]
  refine (add_le_add h4 h5).trans_eq ?_
  rw [htσ]
  ring

/-- `(1 + H/B)^{-σ}`: the main term tends to zero. -/
lemma tendsto_log_rpow {σ B : ℝ} (hσ : 0 < σ) (hB : 1 ≤ B) :
    Tendsto (fun H => Real.log (Real.exp 1 + H / B) * H ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun H : ℝ => Real.log 4 * H ^ (-σ) + Real.log H / H ^ σ) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hσ).const_mul (Real.log 4)).add
      (isLittleO_log_rpow_atTop hσ).tendsto_div_nhds_zero
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with H hH
    refine mul_nonneg (Real.log_nonneg ?_) (Real.rpow_nonneg (by linarith) _)
    have := div_nonneg (show 0 ≤ H by linarith) (show 0 ≤ B by linarith)
    have := Real.add_one_le_exp 1
    linarith
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hH0 : 0 < H := by linarith
    have h2 : Real.log (Real.exp 1 + H / B) ≤ Real.log 4 + Real.log H := by
      rw [← Real.log_mul (by norm_num) hH0.ne']
      have h3 : H / B ≤ H := div_le_self hH0.le hB
      have h4 := Real.exp_one_lt_d9
      have h5 := div_nonneg hH0.le (show 0 ≤ B by linarith)
      refine Real.log_le_log ?_ (by linarith)
      have := Real.exp_pos 1
      linarith
    refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hH0.le _)).trans_eq ?_
    rw [Real.rpow_neg hH0.le]; ring

/-- **Lemma 5.3**: the prices. -/
theorem prices : Prices := by
  classical
  intro s P hs hP
  set σ : ℝ := s / P.a with hσ
  have hσ0 : 0 < σ := div_pos hs (one_pos.trans hP.a1)
  set κ : ℕ := ⌈2 * P.a / s⌉₊ + 1 with hκ
  have hκa : 2 * P.a / s + 1 ≤ κ := by
    rw [hκ]; push_cast
    linarith [Nat.le_ceil (2 * P.a / s)]
  obtain ⟨Cl, hCl, hlev⟩ := level_estimate P hs hP κ
  obtain ⟨Cc, hCc, hcond⟩ := cond_bounds P hP
  set ρ : ℝ := (2:ℝ) ^ (-σ) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg zero_le_two _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hσ0)
  have hsum : Summable fun k : ℕ => (k + 1 : ℝ) * ρ ^ k := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (show ‖ρ‖ < 1 by rwa [Real.norm_of_nonneg hρ0])
    simp only [pow_one] at h1
    refine (h1.add (summable_geometric_of_lt_one hρ0 hρ1)).congr fun k => ?_
    ring
  set Sσ : ℝ := ∑' k : ℕ, (k + 1 : ℝ) * ρ ^ k with hSσ
  have hSσ0 : 0 ≤ Sσ := tsum_nonneg fun k => mul_nonneg (by positivity) (pow_nonneg hρ0 _)
  set Q0 : ℝ := (4 + 4 * P.J) * Cl with hQ0
  have hQ00 : 0 < Q0 := mul_pos (by positivity) hCl
  set ℓ1 : ℝ := Real.log (Real.exp 1 + 1 / 8) with hℓ1
  have hℓ10 : 0 ≤ ℓ1 := Real.log_nonneg (by
    have := Real.add_one_le_exp 1; linarith)
  set A : ℝ := Q0 * Sσ * ℓ1 with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hQ00.le hSσ0) hℓ10
  -- the choice of `B`
  obtain ⟨B, hB8, hBA⟩ : ∃ B : ℝ, 8 ≤ B ∧ A * (B / 8) ^ (-σ) ≤ 1 / 4 := by
    have h : Tendsto (fun B : ℝ => A * (B / 8) ^ (-σ)) atTop (𝓝 (A * 0)) :=
      ((tendsto_rpow_neg_atTop hσ0).comp (tendsto_id.atTop_div_const (by norm_num))).const_mul A
    rw [mul_zero] at h
    obtain ⟨B, h1, h2⟩ := ((h.eventually (Iic_mem_nhds (show (0:ℝ) < 1/4 by norm_num))).and
      (eventually_ge_atTop 8)).exists
    exact ⟨B, h2, h1⟩
  have hB0 : 0 < B := by linarith
  refine ⟨B, hB0, fun u hu => ?_⟩
  -- the choice of `H`
  obtain ⟨H, hHB, hHu⟩ : ∃ H : ℝ, B / 8 ≤ H ∧
      Q0 * B * Sσ * (Real.log (Real.exp 1 + H / B) * H ^ (-σ)) ≤ u / 4 := by
    have h := (tendsto_log_rpow hσ0 (show 1 ≤ B by linarith)).const_mul (Q0 * B * Sσ)
    rw [mul_zero] at h
    obtain ⟨H, h1, h2⟩ := ((h.eventually (Iic_mem_nhds (show (0:ℝ) < u/4 by linarith))).and
      (eventually_ge_atTop (B / 8))).exists
    exact ⟨H, h2, h1⟩
  have hH1 : 1 ≤ H := le_trans (by linarith) hHB
  have hH0 : 0 < H := one_pos.trans_le hH1
  refine ⟨H, fun δ hδ => ?_⟩
  set cK : ℝ := 2 + 3 * (P.a / s) with hcK
  have has : 0 < P.a / s := div_pos (one_pos.trans hP.a1) hs
  have hcK0 : 0 < cK := by positivity
  -- the error terms
  set η : ℝ → ℕ → ℝ := fun H0 d => cK * Real.log d *
    (B * Real.log (Real.exp 1 + H0 / B) * (cK * Real.log d + 1) / d + 4 * Real.log d / d) with hη
  have hlog2 : Tendsto (fun d : ℕ => Real.log d ^ 2 / (d:ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using h
  have hlog1 : Tendsto (fun d : ℕ => Real.log d / (d:ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using h
  have hηlim : ∀ H0, Tendsto (η H0) atTop (𝓝 0) := by
    intro H0
    set b := B * Real.log (Real.exp 1 + H0 / B) with hb
    have h := (hlog2.const_mul (cK * (b * cK + 4))).add (hlog1.const_mul (cK * b))
    rw [mul_zero, mul_zero, add_zero] at h
    refine h.congr fun d => ?_
    simp only [hη, ← hb]
    ring
  have hsmall : ∀ H0, ∀ c : ℝ, 0 < c → ∀ᶠ d : ℕ in atTop, Q0 * η H0 d ≤ c := by
    intro H0 c hc
    have h := (hηlim H0).const_mul Q0
    rw [mul_zero] at h
    exact h.eventually (Iic_mem_nhds hc)
  have hinv : ∀ c : ℝ, 0 < c → ∀ᶠ d : ℕ in atTop, (4 + 4 * P.J) * B / d ≤ c := fun c hc =>
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually (Iic_mem_nhds hc)
  have hexp : ∀ᶠ d : ℕ in atTop, (d:ℝ) ≤ (2 ^ d / 2) * (d:ℝ) ^ (-(κ:ℝ)) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt (κ + 1) (one_lt_two (α := ℝ))
    filter_upwards [h.eventually (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      eventually_ge_atTop 1] with d hd hd1
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
    change (d:ℝ) ^ (κ+1) / 2 ^ d ≤ 1 / 2 at hd
    rw [div_le_iff₀ (by positivity), pow_succ] at hd
    rw [Real.rpow_neg hd0.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linear_combination hd
  have hprob : ∀ᶠ d : ℕ in atTop, 8 * cK * ((d:ℝ) * Real.exp (-1) ^ d)
      + (d:ℝ) * (2 * Real.exp (-1)) ^ d * Real.exp Cc ≤ δ := by
    have he := Real.exp_neg_one_lt_d9
    have h1 := (tendsto_self_mul_const_pow_of_lt_one (Real.exp_pos (-1)).le
      (show Real.exp (-1) < 1 by linarith)).const_mul (8 * cK)
    have h2 := (tendsto_self_mul_const_pow_of_lt_one (r := 2 * Real.exp (-1))
      (by positivity) (by linarith)).mul_const (Real.exp Cc)
    have h := h1.add h2
    rw [mul_zero, zero_mul, add_zero] at h
    exact h.eventually (Iic_mem_nhds hδ)
  have hTH : ∀ H0 : ℝ, ∀ᶠ d : ℕ in atTop, H0 ≤ 2 * (d:ℝ) ^ (2 * P.a / s) := by
    intro H0
    have h := ((tendsto_rpow_atTop (show 0 < 2 * P.a / s by
      have := one_pos.trans hP.a1; positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop two_pos
    exact h.eventually_ge_atTop H0
  filter_upwards [hlev, hcond, hsmall (B/8) (B/8) (by linarith), hsmall H (u/4) (by linarith),
    hinv (B/8) (by linarith), hinv (u/4) (by linarith), hexp, hprob, hTH (B/8), hTH H,
    eventually_ge_atTop (3 * P.J + 5), eventually_ge_atTop 3] with d hld hcd hη1 hη2 hi1 hi2 hexd
    hpr hT1 hT2 hdJ hd3 R hR L0 hL ψ hψ
  have hd1 : 1 ≤ d := by omega
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hd0 : (0:ℝ) < d := one_pos.trans_le hdR
  have hlogd : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le hd0]
    have h1 := Real.exp_one_lt_d9
    have h2 : (3:ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  set m : ℝ := 2 ^ d / 2 with hm
  have hm0 : 0 < m := by positivity
  set T : ℝ := 2 * (d:ℝ) ^ (2 * P.a / s) with hT
  have hT0 : 0 < T := mul_pos two_pos (Real.rpow_pos_of_pos hd0 _)
  -- the number of levels
  set K : ℝ → ℕ := fun H0 => ⌊Real.logb 2 (T / H0)⌋₊ + 1 with hK
  have hKprop : ∀ H0 : ℝ, 1 ≤ H0 → H0 ≤ T →
      T < H0 * 2 ^ K H0 ∧ (∀ k < K H0, H0 * 2 ^ k ≤ T) ∧ (K H0 : ℝ) ≤ cK * Real.log d := by
    intro H0 h1 h2
    have h0 : 0 < H0 := one_pos.trans_le h1
    have hx1 : 1 ≤ T / H0 := by rw [le_div_iff₀ h0, one_mul]; exact h2
    have hx0 : 0 < T / H0 := one_pos.trans_le hx1
    have hl0 : 0 ≤ Real.logb 2 (T / H0) := Real.logb_nonneg one_lt_two hx1
    have hpow : (2:ℝ) ^ (Real.logb 2 (T / H0)) = T / H0 :=
      Real.rpow_logb two_pos (by norm_num) hx0
    refine ⟨?_, fun k hk => ?_, ?_⟩
    · have h3 : Real.logb 2 (T / H0) < (K H0 : ℝ) := by
        simp only [hK]; push_cast; exact Nat.lt_floor_add_one _
      have h4 := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h3
      rw [hpow, Real.rpow_natCast, div_lt_iff₀ h0, mul_comm] at h4
      exact h4
    · have h3 : (k:ℝ) ≤ Real.logb 2 (T / H0) := by
        refine le_trans (Nat.cast_le.2 ?_) (Nat.floor_le hl0)
        simp only [hK] at hk; omega
      have h4 := Real.rpow_le_rpow_of_exponent_le one_le_two h3
      rw [hpow, Real.rpow_natCast, le_div_iff₀ h0, mul_comm] at h4
      exact h4
    · have h3 : (K H0 : ℝ) ≤ Real.logb 2 (T / H0) + 1 := by
        simp only [hK]; push_cast; linarith [Nat.floor_le hl0]
      have h4 : Real.log (T / H0) ≤ Real.log 2 + 2 * P.a / s * Real.log d := by
        refine (Real.log_le_log hx0 (div_le_self hT0.le h1)).trans_eq ?_
        rw [hT, Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hd0 _).ne', Real.log_rpow hd0]
      have hl2 : 0.69 < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have h5 : Real.logb 2 (T / H0) ≤ 1 + 3 * (P.a / s) * Real.log d := by
        rw [Real.logb, div_le_iff₀ (by linarith)]
        refine h4.trans ?_
        have h6 : 0 ≤ P.a / s * Real.log d := mul_nonneg has.le (zero_le_one.trans hlogd)
        have e : 2 * P.a / s * Real.log d = 2 * (P.a / s * Real.log d) := by ring
        have h7 := mul_le_mul_of_nonneg_right (show 2 ≤ 3 * Real.log 2 by linarith) h6
        rw [e]
        linear_combination h7
      rw [hcK]
      linarith
  have hB8T : B / 8 ≤ T := hT1
  have hHT : H ≤ T := hT2
  have hK1 := hKprop (B/8) (by linarith) hB8T
  have hK2 := hKprop H hH1 hHT
  -- the exceptional events
  set LB : ℝ → ℕ → Set (Sym2 (Cube d) → ℝ) := fun H0 k =>
    levelBad P s L0 Cl B (H0 * 2 ^ k) κ d R with hLB
  set Big : Set (Sym2 (Cube d) → ℝ) := ⋃ e : Ed d, {Y | (d:ℝ) < Y e.ed} with hBig
  set Bad : Set (Sym2 (Cube d) → ℝ) :=
    (⋃ k ∈ range (K (B/8)), LB (B/8) k) ∪ (⋃ k ∈ range (K H), LB H k) ∪ Big with hBad
  obtain ⟨hpos, hDb⟩ := hcd R hR
  haveI : IsProbabilityMeasure (condMarks P d R) := by
    unfold condMarks
    exact cond_isProbabilityMeasure fun h => by
      rw [measureReal_def, h] at hpos; simp at hpos
  have hBadp : (condMarks P d R).real Bad ≤ δ := by
    have hLp : ∀ H0 : ℝ, 1 ≤ H0 → H0 ≤ T →
        (condMarks P d R).real (⋃ k ∈ range (K H0), LB H0 k)
          ≤ cK * Real.log d * (2 * Real.exp (-(d:ℝ))) := by
      intro H0 h1 h2
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have h3 : ∀ k ∈ range (K H0), (condMarks P d R).real (LB H0 k)
          ≤ 2 * Real.exp (-(d:ℝ)) := by
        intro k _
        refine (hld R hR L0 hL B hB0 _
          (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ one_le_two))).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hexd)) zero_le_two
      refine (sum_le_card_nsmul _ _ _ h3).trans ?_
      rw [nsmul_eq_mul, card_range]
      exact mul_le_mul_of_nonneg_right (hKprop H0 h1 h2).2.2 (by positivity)
    have hBp : (condMarks P d R).real Big ≤ (d:ℝ) * 2 ^ d * (Real.exp (-(d:ℝ)) * Real.exp Cc) := by
      have h1 : ∀ e : Ed d, (condMarks P d R).real {Y | (d:ℝ) < Y e.ed}
          ≤ Real.exp (-(d:ℝ)) * Real.exp Cc := by
        intro e
        have h2 := hDb {e.ed} {Y | (d:ℝ) < Y e.ed}
          (measurableSet_lt measurable_const (measurable_pi_apply _)) fun Y Y' h => by
            change (d:ℝ) < Y e.ed ↔ (d:ℝ) < Y' e.ed
            rw [h e.ed (mem_singleton_self _)]
        have h3 : (marks d).real {Y | (d:ℝ) < Y e.ed} = Real.exp (-(d:ℝ)) := by
          rw [← expMeasure_real_Ioi (Nat.cast_nonneg d)]
          have h4 : {Y : Sym2 (Cube d) → ℝ | (d:ℝ) < Y e.ed}
              = Function.eval e.ed ⁻¹' Set.Ioi (d:ℝ) := rfl
          rw [h4, measureReal_def, measureReal_def]
          unfold marks
          rw [(measurePreserving_eval (fun _ : Sym2 (Cube d) => expMeasure 1) e.ed).measure_preimage
            measurableSet_Ioi.nullMeasurableSet]
        rw [h3, card_singleton, Nat.cast_one, mul_one] at h2
        refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le)
        exact mul_le_of_le_one_right hCc.le
          (Real.rpow_le_one_of_one_le_of_nonpos hdR (by norm_num))
      rw [hBig]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      refine (sum_le_card_nsmul _ _ _ fun e _ => h1 e).trans ?_
      rw [nsmul_eq_mul, card_univ, card_Ed hd1]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (2:ℝ) ^ d / 2 ≤ 2 ^ d := half_le_self (by positivity)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left this hd0.le
    have hu := (measureReal_union_le (μ := condMarks P d R)
      ((⋃ k ∈ range (K (B/8)), LB (B/8) k) ∪ (⋃ k ∈ range (K H), LB H k)) Big).trans
      (add_le_add (measureReal_union_le _ _) le_rfl)
    refine hu.trans ((add_le_add (add_le_add (hLp _ (by linarith) hB8T) (hLp _ hH1 hHT))
      hBp).trans (le_trans ?_ hpr))
    have hed : Real.exp (-(d:ℝ)) = Real.exp (-1) ^ d := by
      rw [← Real.exp_nat_mul, mul_neg_one]
    have hlog : Real.log d ≤ d := Real.log_le_self hd0.le
    have h1 := mul_le_mul_of_nonneg_right hlog
      (show 0 ≤ 4 * cK * Real.exp (-1) ^ d by positivity)
    have h2 : (d:ℝ) * 2 ^ d * (Real.exp (-1) ^ d * Real.exp Cc)
        = (d:ℝ) * (2 * Real.exp (-1)) ^ d * Real.exp Cc := by
      rw [mul_pow]; ring
    rw [hed, h2]
    have h3 : 0 ≤ 4 * cK * ((d:ℝ) * Real.exp (-1) ^ d) := by positivity
    linear_combination h1 + h3
  -- outside the exceptional events
  refine le_trans (measureReal_mono (fun Y hY => ?_)) hBadp
  by_contra hgood
  refine hY fun f h1 h2 => ?_
  rw [hBad, Set.mem_union, Set.mem_union, not_or, not_or] at hgood
  obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hgood
  set D : Ed d → ℝ := fun e => dfun P s L0 d (Y e.ed) with hD
  have hDT : ∀ e, 0 ≤ D e ∧ D e ≤ T / 2 := by
    intro e
    have hYe : Y e.ed ≤ d := by
      by_contra h
      exact hg3 (Set.mem_iUnion.2 ⟨e, not_le.1 h⟩)
    set W : ℝ := ((d:ℝ) * max (Y e.ed) 0) ^ (1 / s) with hW
    have hW0 : 0 ≤ W := Real.rpow_nonneg (mul_nonneg hd0.le (le_max_right _ _)) _
    have hWd : W ≤ (d:ℝ) ^ (2 / s) := by
      have h3 : (d:ℝ) * max (Y e.ed) 0 ≤ (d:ℝ) ^ (2:ℝ) := by
        rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, pow_two]
        exact mul_le_mul_of_nonneg_left (max_le hYe hd0.le) hd0.le
      have h4 := Real.rpow_le_rpow (mul_nonneg hd0.le (le_max_right _ _)) h3
        (show 0 ≤ 1 / s by positivity)
      rwa [← Real.rpow_mul hd0.le, mul_one_div] at h4
    have h2s : 0 ≤ 2 / s := by positivity
    have hW1 : (1:ℝ) ≤ (d:ℝ) ^ (2 / s) := Real.one_le_rpow hdR h2s
    have hWa : W ^ P.a ≤ (d:ℝ) ^ (2 * P.a / s) := by
      refine (Real.rpow_le_rpow hW0 hWd (one_pos.trans hP.a1).le).trans_eq ?_
      rw [← Real.rpow_mul hd0.le]; congr 1; ring
    have hWle : W ≤ (d:ℝ) ^ (2 * P.a / s) := by
      refine hWd.trans (Real.rpow_le_rpow_of_exponent_le hdR ?_)
      exact div_le_div_of_nonneg_right (by linarith [hP.a1]) hs.le
    have hL1 : L0 ^ (1 - P.a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith [hP.a1])
    refine ⟨le_trans hW0 (le_max_left _ _), ?_⟩
    rw [hT, mul_div_cancel_left₀ _ two_ne_zero]
    exact max_le hWle
      ((mul_le_of_le_one_left (Real.rpow_nonneg hW0 _) hL1).trans hWa)
  have hψ0 : ∀ e : Ed d, 0 ≤ ψ e.ed := flow_nonneg hψ
  -- the two hypotheses in terms of edges
  have hyp1 : ∀ g : Cube d → ℝ, esum d (fun x y => ψ s(x, y) * max (g x - g y) 0)
      = ∑ e : Ed d, ψ e.ed * max (gdiff g e) 0 := fun g => esum_eq _
  have hyp2 : ∀ g : Cube d → ℝ, esum d (fun x y => ψ s(x, y) * |g x - g y|)
      = ∑ e : Ed d, ψ e.ed * |gdiff g e| := fun g => esum_eq _
  have hyp3 : esum d (fun x y => if s(x, y) ∈ R then 0
        else max (f x - f y - dcost P s L0 d Y s(x, y)) 0)
      = ∑ e ∈ ordE R, max (gdiff f e - D e) 0 := by
    rw [esum_eq]
    unfold ordE
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    change (if e.ed ∈ R then 0 else max (gdiff f e - D e) 0) = _
    split_ifs <;> rfl
  rw [hyp1, hyp2] at h1
  rw [hyp1, hyp3] at h2
  set M : (Cube d → ℝ) → ℝ := fun g => ∑ e : Ed d, ψ e.ed * max (gdiff g e) 0 with hM
  -- the estimate for one starting level
  have main : ∀ g : Cube d → ℝ, ∑ e : Ed d, ψ e.ed * |gdiff g e| ≤ 2 * M g →
      ∑ e ∈ ordE R, max (gdiff g e - D e) 0 ≤ B * m → M g ≤ B * m →
      ∀ H0 : ℝ, 1 ≤ H0 → H0 ≤ T → T < H0 * 2 ^ K H0 → (∀ k < K H0, H0 * 2 ^ k ≤ T) →
        (K H0 : ℝ) ≤ cK * Real.log d → Y ∉ (⋃ k ∈ range (K H0), LB H0 k) →
        ∑ e ∈ ordE R, ψ e.ed * (if H0 ≤ gdiff g e then gdiff g e else 0)
          ≤ m * (Q0 * B * Sσ * (Real.log (Real.exp 1 + H0 / B) * H0 ^ (-σ)) + Q0 * η H0 d
            + (4 + 4 * P.J) * B / d) := by
    intro g g1 g2 g3 H0 h01 h0T hKT hKle hKc hnot
    have h00 : 0 < H0 := one_pos.trans_le h01
    have hnorm : ∑ e : Ed d, |gdiff g e| ≤ 6 * B * m * d := by
      have h4 : ∑ e : Ed d, |gdiff g e| ≤ 3 * d * ∑ e : Ed d, ψ e.ed * |gdiff g e| :=
        norm_le_flow hR hψ hdJ g
      refine h4.trans ((mul_le_mul_of_nonneg_left (g1.trans
        (mul_le_mul_of_nonneg_left g3 zero_le_two)) (by positivity)).trans_eq ?_)
      ring
    set ℓ0 : ℝ := Real.log (Real.exp 1 + H0 / B) with hℓ0
    have hℓ00 : 0 ≤ ℓ0 := Real.log_nonneg (by
      have := div_nonneg h00.le hB0.le
      have := Real.add_one_le_exp 1
      linarith)
    set E1 : ℝ := B * ℓ0 * (H0 ^ (-σ)) with hE1
    have hE10 : 0 ≤ E1 := mul_nonneg (mul_nonneg hB0.le hℓ00) (Real.rpow_nonneg h00.le _)
    set E2 : ℝ := B * ℓ0 * (cK * Real.log d + 1) / d + 4 * Real.log d / d with hE2
    have hE20 : 0 ≤ E2 := by
      have h5 : 0 ≤ Real.log d := zero_le_one.trans hlogd
      refine add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hB0.le hℓ00) ?_) hd0.le)
        (div_nonneg (mul_nonneg (by norm_num) h5) hd0.le)
      have := mul_nonneg hcK0.le h5
      linarith
    set w : ℕ → ℝ := fun k => (k + 1 : ℝ) * ρ ^ k with hw
    have hw0 : ∀ k, 0 ≤ w k := fun k => mul_nonneg (by positivity) (pow_nonneg hρ0 _)
    have hδκ : 2 * T * ((d:ℝ) ^ (-(κ:ℝ)) * Real.log d) ≤ 4 * Real.log d / d := by
      have h5 : (d:ℝ) ^ (2 * P.a / s) * (d:ℝ) ^ (-(κ:ℝ)) ≤ (d:ℝ)⁻¹ := by
        rw [← Real.rpow_add hd0, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hdR (by linarith)
      have h6 := mul_le_mul_of_nonneg_right h5
        (show 0 ≤ 4 * Real.log d by linarith)
      rw [hT]
      refine le_trans (le_of_eq ?_) (h6.trans_eq ?_) <;> ring
    set t2 : ℕ → ℝ := fun k => Cl * m * d * (E1 * w k + E2) with ht2
    have hterm : ∀ k < K H0, (#{e ∈ ordE R | H0 * 2 ^ k ≤ gdiff g e} : ℝ) * (H0 * 2 ^ k)
        ≤ t2 k := by
      intro k hk
      have hn : (#{e ∈ ordE R | H0 * 2 ^ k ≤ gdiff g e} : ℝ)
          ≤ Lam Cl σ B (H0 * 2 ^ k) κ d := by
        by_contra hc
        exact hnot (Set.mem_iUnion₂.2 ⟨k, mem_range.2 hk, g, hnorm, g2, not_le.1 hc⟩)
      refine (level_term hCl.le hσ0 hB0 h01 rfl (hKle k hk) hd3 hn).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hρ, ← hℓ0]
      refine add_le_add le_rfl (add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB0.le hℓ00)) hd0.le) hδκ)
      have h7 : ((k:ℝ) + 1) ≤ K H0 := by exact_mod_cast hk
      linarith
    -- the dyadic decomposition with varying bounds
    set Kn := K H0 with hKn
    set S2 : ℝ := ∑ k ∈ range Kn, t2 k with hS2
    have hS2le : S2 ≤ Cl * m * d * (E1 * Sσ + cK * Real.log d * E2) := by
      rw [hS2]
      simp only [ht2]
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hE10)
        (mul_le_mul_of_nonneg_right hKc hE20)) (by positivity)
      exact hsum.sum_le_tsum _ fun k _ => hw0 k
    have hdet : ∑ e ∈ ordE R, ψ e.ed * (if H0 ≤ gdiff g e then gdiff g e else 0)
        ≤ (2 + 2 * P.J) / d * (2 * (B * m) + 2 * S2) := by
      have hpt : ∀ e ∈ ordE R, ψ e.ed * (if H0 ≤ gdiff g e then gdiff g e else 0)
          ≤ (2 + 2 * P.J) / d * (2 * max (gdiff g e - D e) 0
            + ∑ k ∈ range Kn, if H0 * 2 ^ k ≤ gdiff g e then 2 * (H0 * 2 ^ k) else 0) :=
        fun e he => pointwise hψ hd1 g D H0 T Kn h00 hDT hKT e he
      refine (sum_le_sum hpt).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hd0.le)
      rw [sum_add_distrib, ← mul_sum, sum_comm]
      refine add_le_add (mul_le_mul_of_nonneg_left g2 zero_le_two) ?_
      rw [hS2, mul_sum]
      refine sum_le_sum fun k hk => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have := hterm k (mem_range.1 hk)
      linear_combination 2 * this
    refine hdet.trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS2le
      zero_le_two)) (div_nonneg (by positivity) hd0.le)).trans_eq ?_
    have e1 : η H0 d = cK * Real.log d * E2 := by simp only [hη, hE2, ← hℓ0]
    rw [e1, hQ0, hE1]
    field_simp
    ring
  -- first conclusion
  have hMB : ∀ g : Cube d → ℝ, ∑ e : Ed d, ψ e.ed * |gdiff g e| ≤ 2 * M g →
      ∑ e ∈ ordE R, max (gdiff g e - D e) 0 ≤ M g → M g ≤ B * m := by
    intro g g1 g2
    by_contra hbig
    rw [not_le] at hbig
    have hBm : 0 < B * m := mul_pos hB0 hm0
    have hMg : 0 < M g := hBm.trans hbig
    set l : ℝ := B * m / M g with hl
    have hl0 : 0 ≤ l := div_nonneg hBm.le hMg.le
    have hl1 : l ≤ 1 := by rw [hl, div_le_one hMg]; exact hbig.le
    set g' : Cube d → ℝ := fun v => l * g v with hg'
    have hdiff : ∀ e : Ed d, gdiff g' e = l * gdiff g e := fun e => by
      simp only [gdiff, hg']; ring
    have hmax : ∀ e : Ed d, max (gdiff g' e) 0 = l * max (gdiff g e) 0 := fun e => by
      rw [hdiff, mul_max_of_nonneg _ _ hl0, mul_zero]
    have hMg' : M g' = l * M g := by
      simp only [hM, hmax, mul_sum]
      exact sum_congr rfl fun e _ => by ring
    have hMg'' : M g' = B * m := by rw [hMg', hl]; field_simp
    have g1' : ∑ e : Ed d, ψ e.ed * |gdiff g' e| ≤ 2 * M g' := by
      have e : ∑ e : Ed d, ψ e.ed * |gdiff g' e| = l * ∑ e : Ed d, ψ e.ed * |gdiff g e| := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [hdiff, abs_mul, abs_of_nonneg hl0]; ring
      rw [e, hMg']
      exact (mul_le_mul_of_nonneg_left g1 hl0).trans_eq (by ring)
    have g2' : ∑ e ∈ ordE R, max (gdiff g' e - D e) 0 ≤ B * m := by
      have h4 : ∀ e : Ed d, max (gdiff g' e - D e) 0 ≤ l * max (gdiff g e - D e) 0 := by
        intro e
        rw [hdiff, mul_max_of_nonneg _ _ hl0, mul_zero]
        refine max_le_max ?_ le_rfl
        have h5 := mul_le_of_le_one_left (hDT e).1 hl1
        linear_combination h5
      refine (sum_le_sum fun e _ => h4 e).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left g2 hl0).trans_eq ?_
      rw [← hMg', hMg'']
    have h6 := main g' g1' g2' hMg''.le (B/8) (by linarith) hB8T hK1.1 hK1.2.1 hK1.2.2 hg1
    have hsplit : M g' ≤ B / 8 * ∑ e : Ed d, ψ e.ed
        + ∑ e ∈ ordE R, ψ e.ed * (if B / 8 ≤ gdiff g' e then gdiff g' e else 0) := by
      have e1 : ∑ e ∈ ordE R, ψ e.ed * (if B / 8 ≤ gdiff g' e then gdiff g' e else 0)
          = ∑ e : Ed d, ψ e.ed * (if B / 8 ≤ gdiff g' e then gdiff g' e else 0) := by
        unfold ordE
        refine sum_filter_of_ne fun e _ h hc => h ?_
        rw [hψ.zero _ hc, zero_mul]
      rw [e1, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      rw [mul_comm (B/8), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hψ0 e)
      have hB80 : (0:ℝ) ≤ B / 8 := by linarith
      split_ifs with h
      · exact max_le (le_add_of_nonneg_left hB80) (add_nonneg hB80 (hB80.trans h))
      · rw [add_zero]
        exact max_le (not_le.1 h).le hB80
    have htot := flow_total hψ hd1
    have h7 : B / 8 * ∑ e : Ed d, ψ e.ed ≤ B * m / 4 := by
      refine (mul_le_mul_of_nonneg_left htot (show 0 ≤ B / 8 by linarith)).trans_eq ?_
      rw [hm]; ring
    have h8 : Q0 * B * Sσ * (Real.log (Real.exp 1 + B / 8 / B) * (B / 8) ^ (-σ)) ≤ B / 4 := by
      have e : B / 8 / B = 1 / 8 := by field_simp
      rw [e, ← hℓ1]
      have h9 := mul_le_mul_of_nonneg_left hBA hB0.le
      rw [hA] at h9
      linear_combination h9
    have h10 := h6.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h8 hη1) hi1) hm0.le)
    have h11 := hsplit.trans (add_le_add h7 h10)
    rw [hMg''] at h11
    linarith
  have hfirst : M f ≤ B * m := hMB f h1 h2
  refine ⟨by rw [hyp1]; exact hfirst, ?_⟩
  have h6 := main f h1 (h2.trans hfirst) hfirst H hH1 hHT hK2.1 hK2.2.1 hK2.2.2 hg2
  have h7 : esum d (fun x y => ψ s(x, y) * max (f x - f y - H) 0)
      ≤ ∑ e ∈ ordE R, ψ e.ed * (if H ≤ gdiff f e then gdiff f e else 0) := by
    have e1 : ∑ e ∈ ordE R, ψ e.ed * (if H ≤ gdiff f e then gdiff f e else 0)
        = ∑ e : Ed d, ψ e.ed * (if H ≤ gdiff f e then gdiff f e else 0) := by
      unfold ordE
      refine sum_filter_of_ne fun e _ h hc => h ?_
      rw [hψ.zero _ hc, zero_mul]
    rw [e1, esum_eq]
    refine sum_le_sum fun e _ => ?_
    change ψ e.ed * max (gdiff f e - H) 0 ≤ _
    refine mul_le_mul_of_nonneg_left ?_ (hψ0 e)
    split_ifs with h
    · exact max_le (by linarith) (hH0.le.trans h)
    · exact max_le (by linarith [not_le.1 h]) le_rfl
  refine h7.trans (h6.trans ?_)
  rw [mul_comm u]
  refine mul_le_mul_of_nonneg_left ?_ hm0.le
  linarith

end HyperTours
