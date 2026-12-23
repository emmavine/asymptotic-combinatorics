module

public import MatchingPositivity.Decay

/-! # The limit of the variances at a fixed level -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

/-- `γ_{2a} = q^a / (2^a a!)`, `γ_{odd} = 0` -/
noncomputable def gam (q : ℝ) (m : ℕ) : ℝ :=
  if Even m then q ^ (m / 2) / (2 ^ (m / 2) * (m / 2).factorial) else 0

lemma gam_step (q : ℝ) (m : ℕ) : ((m : ℝ) + 2) * gam q (m + 2) = q * gam q m := by
  unfold gam
  by_cases h : Even m
  · obtain ⟨a, rfl⟩ := h
    rw [if_pos (by simp [Nat.even_add]), if_pos (by simp),
      show (a + a + 2) / 2 = a + 1 by omega, show (a + a) / 2 = a by omega, Nat.factorial_succ,
      pow_succ, pow_succ]
    push_cast; field_simp; ring
  · rw [if_neg (by simpa [Nat.even_add] using h), if_neg h]; simp

lemma deriv_lin_inv (α : ℝ) : PowerSeries.derivative (R := ℝ) (lin α)⁻¹ =
    (lin α)⁻¹ * (PowerSeries.C α * (lin α)⁻¹) := by
  have h : PowerSeries.derivative (R := ℝ) (lin α * (lin α)⁻¹) = 0 := by rw [lin_mul_inv]; simp
  rw [Derivation.leibniz] at h
  have h1 : PowerSeries.derivative (R := ℝ) (lin α) = -PowerSeries.C α := by
    ext m
    rw [PowerSeries.coeff_derivative, lin]
    rcases m with _ | m <;> simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_C]
  rw [h1] at h
  simp only [smul_eq_mul] at h
  have h2 := lin_mul_inv α
  linear_combination (lin α)⁻¹ * h - (PowerSeries.derivative (R := ℝ) (lin α)⁻¹) * h2

lemma genF_rec (α β : ℝ) (p s m : ℕ) :
    ((m : ℝ) + 1) * PowerSeries.coeff (m + 1) (genF α β p s) =
      ∑ x ∈ antidiagonal m, PowerSeries.coeff x.1 (genF α β p s) *
        (p * α ^ (x.2 + 1) + s * β ^ (x.2 + 1)) := by
  have h : PowerSeries.derivative (R := ℝ) (genF α β p s) = genF α β p s *
      (PowerSeries.C (p * α) * (lin α)⁻¹ + PowerSeries.C (s * β) * (lin β)⁻¹) := by
    have hp : ∀ (α : ℝ) (p : ℕ), PowerSeries.derivative (R := ℝ) ((lin α)⁻¹ ^ p) =
        (lin α)⁻¹ ^ p * (PowerSeries.C (p * α) * (lin α)⁻¹) := by
      intro α p
      rcases p with _ | p
      · simp
      · rw [Derivation.leibniz_pow, deriv_lin_inv, Nat.add_sub_cancel]
        simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]; ring
    rw [genF, Derivation.leibniz, hp, hp]
    simp only [smul_eq_mul]; ring
  have h1 := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h1
  rw [mul_comm, h1]
  refine sum_congr rfl fun x _ => ?_
  simp only [map_add, PowerSeries.coeff_C_mul, lin_inv, PowerSeries.coeff_mk]
  ring

lemma tendsto_coeff {d : ℕ} (hd : 3 ≤ d) (k m : ℕ) :
    Tendsto (fun n : ℕ => PowerSeries.coeff m
      (genF (1 / (d : ℝ) - 1) (1 / d) (n - k + 1) (n * d - k + 1 - n)) / √n ^ m) atTop
      (𝓝 (gam (((d : ℝ) - 1) / d) m)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  set q : ℝ := ((d : ℝ) - 1) / d with hq
  set α : ℝ := 1 / (d : ℝ) - 1 with hα
  set β : ℝ := 1 / (d : ℝ) with hβ
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hsq
  -- the exponents
  have cp : ∀ᶠ n : ℕ in atTop, ((n - k + 1 : ℕ) : ℝ) = n - (k - 1) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    push_cast [Nat.cast_sub hn]; ring
  have cs : ∀ᶠ n : ℕ in atTop, ((n * d - k + 1 - n : ℕ) : ℝ) = n * (d - 1) - (k - 1) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have h1 : 3 * n ≤ n * d := by nlinarith
    rw [show n * d - k + 1 - n = n * d + 1 - (k + n) by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  -- limits of the coefficients of the logarithmic derivative
  have hb : ∀ j : ℕ, Tendsto (fun n : ℕ => (((n - k + 1 : ℕ) : ℝ) * α ^ (j + 1) +
      ((n * d - k + 1 - n : ℕ) : ℝ) * β ^ (j + 1)) / √n ^ (j + 1)) atTop
      (𝓝 (if j = 1 then q else 0)) := by
    intro j
    -- write as `A n + B` with constants
    set A := α ^ (j + 1) + (d - 1) * β ^ (j + 1) with hA
    set B := -((k : ℝ) - 1) * (α ^ (j + 1) + β ^ (j + 1)) with hB
    have e : ∀ᶠ n : ℕ in atTop, (((n - k + 1 : ℕ) : ℝ) * α ^ (j + 1) +
        ((n * d - k + 1 - n : ℕ) : ℝ) * β ^ (j + 1)) / √n ^ (j + 1) =
        A * (n * (√(n : ℝ))⁻¹ ^ (j + 1)) + B * (√(n : ℝ))⁻¹ ^ (j + 1) := by
      filter_upwards [cp, cs] with n h1 h2
      rw [h1, h2, div_eq_mul_inv, inv_pow, hA, hB]; ring
    refine Tendsto.congr' (e.mono fun _ h => h.symm) ?_
    have hB0 : Tendsto (fun n : ℕ => B * (√(n : ℝ))⁻¹ ^ (j + 1)) atTop (𝓝 0) := by
      have := (hinv.pow (j + 1)).const_mul B; simpa using this
    have hAl : Tendsto (fun n : ℕ => A * (n * (√(n : ℝ))⁻¹ ^ (j + 1))) atTop
        (𝓝 (if j = 1 then q else 0)) := by
      rcases j with _ | _ | j
      · have : A = 0 := by rw [hA, hα, hβ]; field_simp; ring
        simp [this]
      · have hA1 : A = q := by
          rw [hA, hα, hβ, hq]; simp only [zero_add, Nat.reduceAdd]; field_simp; ring
        rw [hA1]
        refine Tendsto.congr' ?_ (tendsto_const_nhds (x := q))
        filter_upwards [eventually_gt_atTop 0] with n hn
        have : (0 : ℝ) < n := by exact_mod_cast hn
        rw [inv_pow, show 0 + 1 + 1 = 2 by rfl, Real.sq_sqrt this.le, mul_inv_cancel₀ this.ne', mul_one]
      · have h1 := (hinv.pow (j + 1)).const_mul A
        rw [zero_pow (by omega), mul_zero] at h1
        rw [if_neg (by omega)]
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have : (0 : ℝ) < n := by exact_mod_cast hn
        have h2 : (n : ℝ) * (√(n : ℝ))⁻¹ ^ 2 = 1 := by
          rw [inv_pow, Real.sq_sqrt this.le, mul_inv_cancel₀ this.ne']
        rw [show j + 1 + 1 + 1 = 2 + (j + 1) by ring, pow_add _ 2 (j + 1)]
        linear_combination (-A * (√(n : ℝ))⁻¹ ^ (j + 1)) * h2
    have := hAl.add hB0
    simpa using this
  -- induction
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · have : ∀ n : ℕ, PowerSeries.coeff 0
          (genF α β (n - k + 1) (n * d - k + 1 - n)) / √n ^ 0 = 1 := by
        intro n; simp [genF, lin_inv]
      simp only [this]
      simp [gam]
    · set F := fun n : ℕ => genF α β (n - k + 1) (n * d - k + 1 - n) with hF
      have h1 : Tendsto (fun n : ℕ => ∑ x ∈ antidiagonal m,
          (PowerSeries.coeff x.1 (F n) / √n ^ x.1) *
          ((((n - k + 1 : ℕ) : ℝ) * α ^ (x.2 + 1) +
            ((n * d - k + 1 - n : ℕ) : ℝ) * β ^ (x.2 + 1)) / √n ^ (x.2 + 1))) atTop
          (𝓝 (∑ x ∈ antidiagonal m, gam q x.1 * (if x.2 = 1 then q else 0))) :=
        tendsto_finsetSum _ fun x hx => (ih x.1 (by have := mem_antidiagonal.1 hx; omega)).mul (hb x.2)
      have h2 : ∑ x ∈ antidiagonal m, gam q x.1 * (if x.2 = 1 then q else 0) =
          (m + 1) * gam q (m + 1) := by
        rcases m with _ | m
        · simp [gam]
        · have := gam_step q m
          push_cast
          rw [show (m : ℝ) + 1 + 1 = m + 2 by ring, this, sum_eq_single (m, 1)]
          · simp; ring
          · rintro ⟨a, b⟩ hx hne
            have := mem_antidiagonal.1 hx
            rw [if_neg, mul_zero]
            rintro rfl; simp at this; exact hne (by simp; omega)
          · intro h; exact absurd (by simp) h
      rw [h2] at h1
      have h3 := h1.const_mul ((m : ℝ) + 1)⁻¹
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      have h4 := genF_rec α β (n - k + 1) (n * d - k + 1 - n) m
      have h5 : ∀ x ∈ antidiagonal m, (PowerSeries.coeff x.1 (F n) / √n ^ x.1) *
          ((((n - k + 1 : ℕ) : ℝ) * α ^ (x.2 + 1) +
            ((n * d - k + 1 - n : ℕ) : ℝ) * β ^ (x.2 + 1)) / √n ^ (x.2 + 1)) =
          (PowerSeries.coeff x.1 (F n) * (((n - k + 1 : ℕ) : ℝ) * α ^ (x.2 + 1) +
            ((n * d - k + 1 - n : ℕ) : ℝ) * β ^ (x.2 + 1))) / √n ^ (m + 1) := by
        intro x hx
        rw [div_mul_div_comm, ← pow_add, ← mem_antidiagonal.1 hx, add_assoc]
      rw [sum_congr rfl h5, ← sum_div, ← h4]
      have : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp

/-- limit of the variance -/
noncomputable def vlim (d k : ℕ) : ℝ :=
  k.factorial * ((d : ℝ) / (d - 1) ^ 2) ^ k * gam (((d : ℝ) - 1) / d) k ^ 2

lemma vlim_even {d : ℕ} (hd : 3 ≤ d) (a : ℕ) :
    vlim d (2 * a) = a.centralBinom / 4 ^ a / ((d : ℝ) - 1) ^ (2 * a) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) ≠ 0 := by linarith
  rw [vlim, gam, if_pos (by simp), Nat.mul_div_cancel_left _ (by norm_num), Nat.centralBinom,
    Nat.cast_choose ℝ (show a ≤ 2 * a by omega), show 2 * a - a = a by omega,
    show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have h3 : (a.factorial : ℝ) ≠ 0 := by positivity
  generalize (d : ℝ) - 1 = D at *
  have k1 : (d / D ^ 2) ^ (2 * a) * ((D / d) ^ a) ^ 2 = 1 / D ^ (2 * a) := by
    rw [← pow_mul, mul_comm a 2, ← mul_pow, one_div, ← inv_pow]; congr 1; field_simp
  calc _ = ((2 * a).factorial : ℝ) * ((d / D ^ 2) ^ (2 * a) * ((D / d) ^ a) ^ 2) /
        (2 ^ a * a.factorial) ^ 2 := by ring
    _ = _ := by rw [k1]; field_simp

lemma vlim_odd (d a : ℕ) : vlim d (2 * a + 1) = 0 := by
  rw [vlim, gam, if_neg (by simp)]; simp

lemma tendsto_choose_div (k : ℕ) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => ((f n).choose k : ℝ) / (f n : ℝ) ^ k) atTop (𝓝 (1 / k.factorial)) := by
  have h : Tendsto (fun m : ℕ => (m.choose k : ℝ) / (m : ℝ) ^ k) atTop (𝓝 (1 / k.factorial)) := by
    have h1 : Tendsto (fun m : ℕ => (∏ s ∈ range k, (1 - (s : ℝ) / m)) / k.factorial) atTop
        (𝓝 ((∏ _s ∈ range k, (1 - 0 : ℝ)) / k.factorial)) :=
      (tendsto_finsetProd _ fun s _ =>
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)).div_const _
    simp only [sub_zero, prod_const_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
    have : ∏ s ∈ range k, (1 - (s : ℝ) / m) = (∏ s ∈ range k, ((m : ℝ) - s)) / m ^ k := by
      have h2 : ∀ s ∈ range k, 1 - (s : ℝ) / m = (m - s) / m := fun s _ => by field_simp
      rw [prod_congr rfl h2, prod_div_distrib, prod_const, card_range]
    rw [this]; ring
  exact h.comp hf

lemma hasSum_centralBinom {x : ℝ} (hx : |x| < 1) :
    HasSum (fun a : ℕ => (a.centralBinom : ℝ) / 4 ^ a * x ^ a) (1 / (1 - x) ^ (1 / 2 : ℝ)) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum (y := x)
    (by simpa [enorm_eq_nnnorm, ← NNReal.coe_lt_one] using hx)
  rw [zero_add] at h
  refine h.congr_fun fun a => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq]
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) a
  rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h1
  have h2 : ∀ a : ℕ, (ascPochhammer ℝ a).eval (1 / 2 : ℝ) = ∏ j ∈ range a, ((1 / 2 : ℝ) + j) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]
  have h3 : ∀ a : ℕ, ∏ j ∈ range a, ((1 / 2 : ℝ) + j) = a.factorial * (a.centralBinom / 4 ^ a) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      have h4 : ((a : ℝ) + 1) * (a + 1).centralBinom = 2 * (2 * a + 1) * a.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ a
      rw [prod_range_succ, ih, Nat.factorial_succ, pow_succ]
      push_cast; field_simp
      linear_combination (-2 : ℝ) * h4
  rw [h2, h3] at h1
  have h5 : (a.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_left_cancel₀ h5 h1]; simp

theorem tendsto_VV {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    Tendsto (fun n => VV n d k) atTop (𝓝 (vlim d k)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have t1 : Tendsto (fun n : ℕ => n * d) atTop atTop :=
    tendsto_id.atTop_mul_const' (by omega)
  have t2 : Tendsto (fun n : ℕ => n * d - n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    have : 3 * n ≤ n * d := by nlinarith
    simp only [id]; omega
  have a1 := tendsto_choose_div k t1
  have a2 := tendsto_choose_div k t2
  have a3 := tendsto_coeff hd k k
  have a4 := ((a1.div (a2.pow 2) (by positivity)).mul (a3.pow 2)).mul_const
    (((d : ℝ) / (d - 1) ^ 2) ^ k)
  have e : (1 / (k.factorial : ℝ)) / (1 / (k.factorial : ℝ)) ^ 2 *
      gam (((d : ℝ) - 1) / d) k ^ 2 * ((d : ℝ) / (d - 1) ^ 2) ^ k = vlim d k := by
    rw [vlim]; field_simp
  rw [e] at a4
  refine a4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have c : ((n * d - n : ℕ) : ℝ) = n * (d - 1) := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hs : (√(n : ℝ) ^ k) ^ 2 = (n : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hn'.le]
  simp only [Pi.div_apply]
  rw [VV, AA, c, div_pow (PowerSeries.coeff k _), hs]
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  push_cast
  simp only [mul_pow, div_pow]
  by_cases hB : ((n * d - n).choose k : ℝ) = 0
  · simp [hB]
  field_simp
  rw [← pow_mul, ← pow_mul, mul_comm 2 k]; ring

end MatchingPositivity
