module

public import DesignCount.Estimate

@[expose] public section

/-!
# The choice of the scales

With `ρ = n^β` and `z² ≤ 2 n^(-α)`, where `16 β ≤ α`, all conditions hold for large `n`, and the
relative error is smaller than any given power of `n` if the number of steps is large (`scales`).
-/

namespace DesignCount

open Filter Topology

noncomputable section

/-! ## Inequalities for a fixed large scale -/

section Fixed

variable {t q n k : ℕ} {z x : ℝ}

theorem z_pow (hz : 0 < z) (hx : 1 ≤ x) (hzx : z * x ^ 8 ≤ 2) {j : ℕ} (hj : j ≤ 8) :
    z * x ^ j ≤ 2 :=
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hj) hz.le) hzx

theorem sizeR_le (hz : 0 < z) (hx : 1 ≤ x) (hzx : z * x ^ 8 ≤ 2) :
    sizeR t q z x ≤ 4 * (q.choose t : ℝ) ^ 2 / x := by
  have h := z_pow hz hx hzx (j := 3) (by norm_num)
  rw [le_div_iff₀ (by linarith)]
  unfold sizeR
  have hb : 0 ≤ (q.choose t : ℝ) ^ 2 := by positivity
  nlinarith

/-- The constant of the rate. -/
def rateConst (t q k : ℕ) : ℝ :=
  16 * (2 * q.choose t * inverseConst t q t ^ 2 + 4 * inverseConst t q t) * k *
    (q.choose t : ℝ) ^ 2 + 128 * (k : ℝ) ^ 2

theorem rateConst_nonneg (t q k : ℕ) : 0 ≤ rateConst t q k := by
  have := inverseConst_nonneg t q t
  unfold rateConst; positivity

theorem rate_small (hz : 0 < z) (hx : 1 ≤ x) (hzx : z * x ^ 8 ≤ 2) (hk : 1 ≤ k)
    (hL : spreadBound t q ≤ x) : rate t q k z x ≤ rateConst t q k / x := by
  have hx0 : 0 < x := by linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hc := inverseConst_nonneg t q t
  have hs := sizeR_le (t := t) (q := q) hz hx hzx
  have hs' : sizeR t q z x ≤ 4 * (q.choose t : ℝ) ^ 2 :=
    hs.trans (div_le_self (by positivity) hx)
  have hs0 : 0 ≤ sizeR t q z x := by unfold sizeR; positivity
  unfold rate gain
  have e₁ : (2 * (q.choose t : ℝ) * inverseConst t q t ^ 2 + 4 * inverseConst t q t) *
      sizeR t q z x / (x / (4 * k)) =
      (2 * (q.choose t : ℝ) * inverseConst t q t ^ 2 + 4 * inverseConst t q t) * (4 * k) *
        sizeR t q z x / x := by field_simp
  have e₂ : 8 * spreadBound t q / (x / (4 * k)) ^ 2 =
      128 * (k : ℝ) ^ 2 * (spreadBound t q / x) / x := by field_simp; ring
  rw [e₁, e₂, ← add_div, rateConst]
  refine div_le_div_of_nonneg_right ?_ hx0.le
  refine add_le_add ?_ ?_
  · calc _ ≤ (2 * (q.choose t : ℝ) * inverseConst t q t ^ 2 + 4 * inverseConst t q t) * (4 * k) *
          (4 * (q.choose t : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  · have : spreadBound t q / x ≤ 1 := (div_le_one hx0).mpr hL
    nlinarith [sq_nonneg (k : ℝ)]

theorem drift_small (hz : 0 < z) (hx : 1 ≤ x) (hzx : z * x ^ 8 ≤ 2) :
    drift t q k z x ≤ k * inverseConst t q t * (4 * (q.choose t : ℝ) ^ 2) / x := by
  have hc := inverseConst_nonneg t q t
  have hs := sizeR_le (t := t) (q := q) hz hx hzx
  unfold drift
  calc (k : ℝ) * (inverseConst t q t * sizeR t q z x) ≤
        k * (inverseConst t q t * (4 * (q.choose t : ℝ) ^ 2 / x)) := by gcongr
    _ = _ := by ring

theorem tilt_small (hz : 0 < z) (hx : 1 ≤ x) (hzx : z * x ^ 8 ≤ 2) (hk : 1 ≤ k)
    (hxc : 32 * (k : ℝ) ^ 2 * inverseConst t q t * (q.choose t : ℝ) ^ 2 ≤ x) :
    tilt t q k z x ≤ 64 * (k : ℝ) ^ 2 * inverseConst t q t * (q.choose t : ℝ) ^ 2 / x := by
  have hx0 : 0 < x := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc := inverseConst_nonneg t q t
  have hs := sizeR_le (t := t) (q := q) hz hx hzx
  have hs' : sizeR t q z x ≤ 4 * (q.choose t : ℝ) ^ 2 :=
    hs.trans (div_le_self (by positivity) hx)
  have hs0 : 0 ≤ sizeR t q z x := by unfold sizeR; positivity
  set y := inverseConst t q t * (2 * sizeR t q z x / (x / (4 * k))) with hy
  have hy0 : 0 ≤ y := by positivity
  set w := 32 * (k : ℝ) ^ 2 * inverseConst t q t * (q.choose t : ℝ) ^ 2 / x with hw
  have hw1 : w ≤ 1 := (div_le_one hx0).mpr hxc
  have hw0 : 0 ≤ w := by positivity
  have hyw : k * y ≤ w := by
    have e : k * y = 8 * (k : ℝ) ^ 2 * inverseConst t q t * sizeR t q z x / x := by
      rw [hy]; field_simp; ring
    rw [e, hw]
    refine div_le_div_of_nonneg_right ?_ hx0.le
    calc _ ≤ 8 * (k : ℝ) ^ 2 * inverseConst t q t * (4 * (q.choose t : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  have h₁ : (1 + y) ^ k ≤ Real.exp w := by
    calc (1 + y) ^ k ≤ Real.exp y ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) k
      _ = Real.exp (k * y) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hyw
  have h₂ : Real.exp w ≤ 1 + 2 * w := by
    have := Real.abs_exp_sub_one_sub_id_le (x := w) (by rwa [abs_of_nonneg hw0])
    nlinarith [(abs_le.mp this).2]
  unfold tilt
  calc (1 + y) ^ k - 1 ≤ 2 * w := by linarith
    _ = _ := by rw [hw]; ring

theorem loss_small {b d : ℝ} (hb : 0 ≤ b) (hz : 0 < z) (hx : 1 ≤ x) (hzx : z * x ^ 8 ≤ 2)
    (hd0 : 0 ≤ d) (hd : d ≤ 1) :
    (z ^ 2)⁻¹ * loss b (z * x / 4) (z * d) ≤ (2 * b ^ 2 + 32 * b ^ 3) * x := by
  have e : (z ^ 2)⁻¹ * loss b (z * x / 4) (z * d) =
      3 / 2 * b ^ 2 * d ^ 2 + b ^ 2 * x * d / 4 + 2 * b ^ 3 * (z * (x / 4 + d) ^ 3) := by
    unfold loss; field_simp
  have h₁ : z * (x / 4 + d) ^ 3 ≤ 16 := by
    calc z * (x / 4 + d) ^ 3 ≤ z * (2 * x) ^ 3 := by gcongr; linarith
      _ = 8 * (z * x ^ 3) := by ring
      _ ≤ 16 := by linarith [z_pow hz hx hzx (j := 3) (by norm_num)]
  have h₂ : d ^ 2 ≤ 1 := pow_le_one₀ hd0 hd
  rw [e]
  have hb2 : 0 ≤ b ^ 2 := by positivity
  have hb3 : 0 ≤ b ^ 3 := by positivity
  have h₃ : 3 / 2 * b ^ 2 * d ^ 2 ≤ 3 / 2 * b ^ 2 * x := by
    have : d ^ 2 ≤ x := h₂.trans hx
    gcongr
  have h₄ : b ^ 2 * x * d / 4 ≤ b ^ 2 * x / 4 := by
    have : 0 ≤ b ^ 2 * x := by positivity
    nlinarith
  have h₅ : 2 * b ^ 3 * (z * (x / 4 + d) ^ 3) ≤ 2 * b ^ 3 * 16 := by gcongr
  nlinarith

end Fixed

/-! ## Large `n` -/

theorem power_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β) atTop atTop :=
  (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop

theorem log_small {β : ℝ} (hβ : 0 < β) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ (n : ℝ) ^ β := by
  have h := (isLittleO_log_rpow_atTop hβ).comp_tendsto tendsto_natCast_atTop_atTop
  have h₁ := h.bound (show 0 < (|C| + 1)⁻¹ by positivity)
  filter_upwards [h₁, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  simp only [Function.comp_apply, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (Real.log_nonneg hn1'), 
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ β by positivity),
    le_inv_mul_iff₀ (show (0 : ℝ) < |C| + 1 by positivity)] at hn
  have := Real.log_nonneg hn1'
  nlinarith [le_abs_self C]

theorem choose_le_pow_real (n t : ℕ) : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by
  exact_mod_cast Nat.choose_le_pow n t

theorem spread_small (t q : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, spreadBound t q ≤ (n : ℝ) ^ β :=
  (power_tendsto hβ).eventually_ge_atTop _

theorem exp_small {β : ℝ} (hβ : 0 < β) (Q : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) ^ β) ≤ (n : ℝ) ^ (-Q) := by
  filter_upwards [log_small hβ Q, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.rpow_def_of_pos hn0 (-Q)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The size conditions, for a fixed large scale. -/
theorem sizes_of_large {t q k : ℕ} {z x C₀ : ℝ} (htq : t < q) (hz : 0 < z) (hx1 : 1 ≤ x)
    (hzx : z * x ^ 8 ≤ 2) (hk1 : 1 ≤ k) (hC₀ : 0 ≤ C₀)
    (f₁ : 16 * k * (inverseConst t q t * (4 * (q.choose t : ℝ) ^ 2)) + 1 ≤ x)
    (f₂ : rateConst t q k ≤ x)
    (f₃ : 2 * (1 + C₀) * (64 * (k : ℝ) ^ 2 * inverseConst t q t * (q.choose t : ℝ) ^ 2) + 1 ≤ x)
    (f₄ : 4 * (q.choose t : ℝ) + 4 * period' t q + 2 ≤ x) (f₆ : spreadBound t q ≤ x) :
    z * (q.choose t * x) ≤ 1 ∧ 4 * (inverseConst t q t * sizeR t q z x) ≤ x / (4 * k) ∧
      rate t q k z x ≤ 1 ∧ 2 * (1 + C₀) * tilt t q k z x ≤ 1 ∧
      q.choose t * (z * (x / 4 + drift t q k z x)) < 1 ∧
      2 * period' t q * (z * x / 8) < 1 ∧ drift t q k z x ≤ 1 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set b : ℝ := (q.choose t : ℝ) with hb
  have hb1 : 1 ≤ b := by rw [hb]; exact_mod_cast Nat.choose_pos htq.le
  set c := inverseConst t q t with hc
  have hc0 : 0 ≤ c := inverseConst_nonneg t q t
  set H : ℝ := (period' t q : ℝ) with hH
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  have hx0 : 0 < x := by linarith
  have hsz := sizeR_le (t := t) (q := q) hz hx1 hzx
  have hrate := rate_small hz hx1 hzx hk1 f₆
  have hdr := drift_small (t := t) (q := q) (k := k) hz hx1 hzx
  have hdr0 : 0 ≤ drift t q k z x := by
    have : 0 ≤ sizeR t q z x := by unfold sizeR; positivity
    unfold drift; positivity
  have hdr1 : drift t q k z x ≤ 1 := hdr.trans (by
    rw [div_le_one hx0]
    have : 0 ≤ (k : ℝ) * (c * (4 * b ^ 2)) := by positivity
    linarith)
  have hzx1 : z * x ≤ 2 / x := by
    rw [le_div_iff₀ hx0]
    have := z_pow hz hx1 hzx (j := 2) (by norm_num)
    linarith
  have hzb : z * (b * x) < 1 / 2 := by
    have h₁ : b * (z * x) ≤ b * (2 / x) := by gcongr
    have h₂ : b * (2 / x) < 1 / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hx0]; linarith
    linarith
  refine ⟨by linarith, ?_, hrate.trans (by rw [div_le_one hx0]; exact f₂), ?_, ?_, ?_, hdr1⟩
  · have h₁ : 4 * (c * sizeR t q z x) ≤ 4 * (c * (4 * b ^ 2 / x)) := by gcongr
    refine h₁.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h₂ : 4 * (c * (4 * b ^ 2 / x)) * (4 * k) = 16 * k * (c * (4 * b ^ 2)) / x := by ring
    rw [h₂, div_le_iff₀ hx0]
    have h₃ : x * 1 ≤ x * x := by gcongr
    linarith
  · have h₀ : 0 ≤ (k : ℝ) ^ 2 * c * b ^ 2 := by positivity
    have h₀' : 0 ≤ C₀ * ((k : ℝ) ^ 2 * c * b ^ 2) := by positivity
    have h₁ := tilt_small (t := t) (q := q) hz hx1 hzx hk1 (by linarith)
    calc 2 * (1 + C₀) * tilt t q k z x ≤
          2 * (1 + C₀) * (64 * (k : ℝ) ^ 2 * c * b ^ 2 / x) := by gcongr
      _ = 2 * (1 + C₀) * (64 * (k : ℝ) ^ 2 * c * b ^ 2) / x := by ring
      _ ≤ 1 := by rw [div_le_one hx0]; linarith
  · have h₁ : b * (z * (x / 4 + drift t q k z x)) ≤ b * (z * (2 * x)) := by
      gcongr; linarith
    have h₂ : b * (z * (2 * x)) = 2 * (z * (b * x)) := by ring
    linarith
  · have h₁ : 2 * H * (z * x / 8) ≤ 2 * H * (2 / x / 8) := by gcongr
    have h₂ : 2 * H * (2 / x / 8) < 1 := by
      rw [show 2 * H * (2 / x / 8) = H / 2 / x by ring, div_lt_one hx0]; linarith
    linarith

/-- The conditions of a scheme, for a fixed large scale. -/
theorem scheme_of_large {t q n k : ℕ} {p z x C₀ : ℝ} (htq : t < q) (hn : 4 * q ≤ n)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hz : 0 < z) (hx1 : 1 ≤ x) (hzx : z * x ^ 8 ≤ 2)
    (hscale : z ^ 2 * (p * (1 - p) * topIndex t q n) = 1) (hk1 : 1 ≤ k) (hC₀ : 0 ≤ C₀)
    (f₁ : 16 * k * (inverseConst t q t * (4 * (q.choose t : ℝ) ^ 2)) + 1 ≤ x)
    (f₂ : rateConst t q k ≤ x)
    (f₃ : 2 * (1 + C₀) * (64 * (k : ℝ) ^ 2 * inverseConst t q t * (q.choose t : ℝ) ^ 2) + 1 ≤ x)
    (f₄ : 4 * (q.choose t : ℝ) + 4 * period' t q + 2 ≤ x) (f₆ : spreadBound t q ≤ x) :
    Scheme t q n k p z x C₀ ∧ 2 * period' t q * (z * x / 8) < 1 ∧ drift t q k z x ≤ 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := sizes_of_large htq hz hx1 hzx hk1 hC₀ f₁ f₂ f₃ f₄ f₆
  exact ⟨{ htq := htq, hn := hn, p_pos := hp₀, p_lt := hp₁, z_pos := hz, scale := hscale
           ρ_pos := by linarith, hk := hk1, C_nonneg := hC₀, region := h₁, step := h₂
           rate_le := h₃, tilt_le := h₄, drift_le := h₅ }, h₆, h₇⟩

/-- The relative error, for a fixed large scale. -/
theorem error_of_large {t q n k : ℕ} {p z x K A y : ℝ} (hx1 : 1 ≤ x) (hz : 0 < z)
    (hzx : z * x ^ 8 ≤ 2) (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hg : p * (1 - p) * topIndex t q n = (z ^ 2)⁻¹) (hlog : Real.log (z ^ 2)⁻¹ ≤ q * x)
    (hdr0 : 0 ≤ drift t q k z x) (hdr1 : drift t q k z x ≤ 1)
    (f₅ : 7680 * K * (Real.log 2 + (2 * (q.choose t : ℝ) ^ 2 + 32 * (q.choose t : ℝ) ^ 3) +
      A * (1 + q) + 1) ≤ x) (hr0 : 0 ≤ rest t q n k z x) (hr : rest t q n k z x ≤ y)
    (hy1 : y ≤ 1) (hNe : (n.choose t : ℝ) * Real.exp (-x) ≤ y) :
    relError t q n k p z x K A ≤ 11 * y := by
  set b : ℝ := (q.choose t : ℝ) with hb
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hK0 : 0 < K := by linarith
  have hx0 : 0 < x := by linarith
  have hl2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hAq : 0 ≤ A * (1 + q) := by positivity
  have hbb : 0 ≤ 2 * b ^ 2 + 32 * b ^ 3 := by positivity
  have hy0 : 0 ≤ y := le_trans (by positivity) hNe
  have hcost : cost t q n k p z x K A ≤ -x := by
    have h₁ := loss_small (b := b) hb0 hz hx1 hzx hdr0 hdr1
    have h₂ : (Real.log 2 + (2 * b ^ 2 + 32 * b ^ 3) + A * (1 + q) + 1) * x ≤
        x ^ 2 / (7680 * K) := by
      rw [le_div_iff₀ (by positivity)]
      calc _ = 7680 * K * (Real.log 2 + (2 * b ^ 2 + 32 * b ^ 3) + A * (1 + q) + 1) * x := by ring
        _ ≤ x * x := by gcongr
        _ = _ := by ring
    have h₃ : A * (1 + Real.log (z ^ 2)⁻¹) ≤ A * (1 + q) * x := by
      have : 1 + Real.log (z ^ 2)⁻¹ ≤ (1 + q) * x := by linarith
      calc _ ≤ A * ((1 + q) * x) := by gcongr
        _ = _ := by ring
    have h₄ : Real.log 2 * 1 ≤ Real.log 2 * x := by gcongr
    unfold cost
    rw [hg]
    linarith
  have t₁ : Real.exp (n.choose t * Real.exp (cost t q n k p z x K A)) - 1 ≤ 2 * y := by
    have h₁ : (n.choose t : ℝ) * Real.exp (cost t q n k p z x K A) ≤ y := by
      refine le_trans ?_ hNe
      gcongr
    have h₂ := Real.exp_le_exp.mpr h₁
    have h₃ := Real.abs_exp_sub_one_sub_id_le (x := y) (by rwa [abs_of_nonneg hy0])
    have h₄ : y ^ 2 ≤ y := by nlinarith
    linarith [(abs_le.mp h₃).2]
  have t₁0 : 0 ≤ Real.exp (n.choose t * Real.exp (cost t q n k p z x K A)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have he : Real.exp (rest t q n k z x) ≤ 3 := by
    refine (Real.exp_le_exp.mpr (hr.trans hy1)).trans ?_
    linarith [Real.exp_one_lt_d9]
  have t₂ : (n.choose t : ℝ) * Real.exp (1 / 2 - x ^ 2 / (256 * K)) ≤ 3 * y := by
    have h₁ : x ≤ x ^ 2 / (256 * K) := by
      rw [le_div_iff₀ (by positivity)]
      have h₈ : 256 * K ≤ x := by
        refine le_trans ?_ f₅
        have : 7680 * K * 1 ≤ 7680 * K * (Real.log 2 + (2 * b ^ 2 + 32 * b ^ 3) + A * (1 + q) + 1) := by
          gcongr; linarith
        linarith
      calc x * (256 * K) ≤ x * x := by gcongr
        _ = _ := by ring
    have h₂ : Real.exp (1 / 2 - x ^ 2 / (256 * K)) ≤ 3 * Real.exp (-x) := by
      calc Real.exp (1 / 2 - x ^ 2 / (256 * K)) ≤ Real.exp (1 + -x) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 * Real.exp (-x) := Real.exp_add _ _
        _ ≤ _ := by
            have := Real.exp_one_lt_d9
            gcongr; linarith
    calc _ ≤ (n.choose t : ℝ) * (3 * Real.exp (-x)) := by gcongr
      _ = 3 * (n.choose t * Real.exp (-x)) := by ring
      _ ≤ _ := by linarith
  have : Real.exp (rest t q n k z x) *
      (Real.exp (n.choose t * Real.exp (cost t q n k p z x K A)) - 1) ≤ 3 * (2 * y) :=
    mul_le_mul he t₁ t₁0 (by norm_num)
  unfold relError
  linarith

/-- The remainder after many steps. -/
theorem rest_small {t q n k : ℕ} {z β P : ℝ} (hn1 : (1 : ℝ) ≤ n) (hz : 0 < z)
    (hx1 : 1 ≤ (n : ℝ) ^ β) (hzx : z * ((n : ℝ) ^ β) ^ 8 ≤ 2) (hk1 : 1 ≤ k)
    (hkβ : P + t + 1 + β ≤ β * k / 2) (f₂ : rateConst t q k ^ 2 ≤ (n : ℝ) ^ β)
    (f₃ : 4 * (q.choose t : ℝ) ^ 2 ≤ (n : ℝ) ^ β) (f₆ : spreadBound t q ≤ (n : ℝ) ^ β) :
    0 ≤ rest t q n k z ((n : ℝ) ^ β) ∧
      rest t q n k z ((n : ℝ) ^ β) ≤ (n : ℝ) ^ (-(P + 1)) := by
  have hn0 : (0 : ℝ) < n := by linarith
  set x := (n : ℝ) ^ β with hx
  have hx0 : 0 < x := by linarith
  have hsz := sizeR_le (t := t) (q := q) hz hx1 hzx
  have hsz0 : 0 ≤ sizeR t q z x := by unfold sizeR; positivity
  have hrc := rateConst_nonneg t q k
  have hrate := rate_small hz hx1 hzx hk1 f₆
  have hrate0 : 0 ≤ rate t q k z x := by
    have := inverseConst_nonneg t q t
    have := spreadBound_nonneg t q
    unfold rate gain; positivity
  have hNn : (n.choose t : ℝ) ≤ (n : ℝ) ^ (t : ℝ) := by
    rw [Real.rpow_natCast]; exact choose_le_pow_real n t
  refine ⟨by unfold rest; positivity, ?_⟩
  have h₁ : rate t q k z x ≤ (n : ℝ) ^ (-(β / 2)) := by
    refine hrate.trans ?_
    have h₂ : (n : ℝ) ^ (-(β / 2)) = (n : ℝ) ^ (β / 2) / x := by
      rw [hx, ← Real.rpow_sub hn0]; congr 1; ring
    rw [h₂]
    refine div_le_div_of_nonneg_right ?_ hx0.le
    have h₃ : ((n : ℝ) ^ (β / 2)) ^ 2 = x := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    refine (pow_le_pow_iff_left₀ hrc (by positivity) two_ne_zero).mp ?_
    rw [h₃]; exact f₂
  have h₂ : rate t q k z x ^ k ≤ (n : ℝ) ^ (-(β * k / 2)) := by
    refine (pow_le_pow_left₀ hrate0 h₁ k).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; ring
  have h₃ : sizeR t q z x ≤ 1 := hsz.trans (by rw [div_le_one hx0]; exact f₃)
  unfold rest
  calc _ ≤ (n : ℝ) ^ (-(β * k / 2)) * 1 * ((n : ℝ) ^ (t : ℝ) * (x / 2)) := by gcongr
    _ ≤ (n : ℝ) ^ (-(β * k / 2)) * 1 * ((n : ℝ) ^ (t : ℝ) * x) := by gcongr; linarith
    _ = (n : ℝ) ^ (-(β * k / 2) + (t + β)) := by
        rw [mul_one, hx, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

/-- The relation between the two scales. -/
theorem scale_relation {n : ℕ} {z α β : ℝ} (hn1 : (1 : ℝ) ≤ n) (hz : 0 < z)
    (hαβ : 16 * β ≤ α) (hz2 : z ^ 2 ≤ 2 * (n : ℝ) ^ (-α)) : z * ((n : ℝ) ^ β) ^ 8 ≤ 2 := by
  have hn0 : (0 : ℝ) < n := by linarith
  set x := (n : ℝ) ^ β with hx
  have hx0 : 0 < x := by positivity
  have h₁ : x ^ 16 * (n : ℝ) ^ (-α) ≤ 1 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    refine Real.rpow_le_one_of_one_le_of_nonpos hn1 ?_
    push_cast; linarith
  have h₂ : (z * x ^ 8) ^ 2 ≤ 2 ^ 2 := by
    calc (z * x ^ 8) ^ 2 = z ^ 2 * x ^ 16 := by ring
      _ ≤ 2 * (n : ℝ) ^ (-α) * x ^ 16 := by gcongr
      _ ≤ 2 ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp h₂

/-- **All conditions hold for large `n`.** -/
theorem scales {t q : ℕ} (htq : t < q) {α β P C₀ K A : ℝ} (hβ : 0 < β) (hαβ : 16 * β ≤ α)
    (hP : 0 ≤ P) (hC₀ : 0 ≤ C₀) (hK : 1 ≤ K) (hA : 0 ≤ A) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ᶠ n : ℕ in atTop, ∀ z p : ℝ, 0 < z → z ^ 2 ≤ 2 * (n : ℝ) ^ (-α) →
      (z ^ 2)⁻¹ ≤ (n : ℝ) ^ q → 0 < p → p < 1 →
      z ^ 2 * (p * (1 - p) * topIndex t q n) = 1 →
      Scheme t q n k p z ((n : ℝ) ^ β) C₀ ∧ 2 * period' t q * (z * (n : ℝ) ^ β / 8) < 1 ∧
        1 ≤ p * (1 - p) * topIndex t q n ∧ rest t q n k z ((n : ℝ) ^ β) ≤ 1 ∧
        relError t q n k p z ((n : ℝ) ^ β) K A ≤ (n : ℝ) ^ (-P) := by
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge (2 * (P + t + 1 + β) / β)
  refine ⟨k₁ + 1, by omega, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hkβ : P + t + 1 + β ≤ β * k / 2 := by
    have h₁ : (k₁ : ℝ) ≤ k := by exact_mod_cast (by omega : k₁ ≤ k)
    have h₂ := hk₁.trans h₁
    rw [div_le_iff₀ hβ] at h₂
    linarith
  have hX := power_tendsto hβ
  filter_upwards [hX.eventually_ge_atTop (16 * k * (inverseConst t q t * (4 * (q.choose t : ℝ) ^ 2)) + 1),
    hX.eventually_ge_atTop (rateConst t q k ^ 2), hX.eventually_ge_atTop (rateConst t q k),
    hX.eventually_ge_atTop
      (2 * (1 + C₀) * (64 * (k : ℝ) ^ 2 * inverseConst t q t * (q.choose t : ℝ) ^ 2) + 1),
    hX.eventually_ge_atTop (4 * (q.choose t : ℝ) + 4 * period' t q + 2),
    hX.eventually_ge_atTop (7680 * K * (Real.log 2 + (2 * (q.choose t : ℝ) ^ 2 +
      32 * (q.choose t : ℝ) ^ 3) + A * (1 + q) + 1)),
    hX.eventually_ge_atTop (4 * (q.choose t : ℝ) ^ 2),
    hX.eventually_ge_atTop 1,
    spread_small t q hβ, log_small hβ 1, exp_small hβ (P + 1 + t), eventually_ge_atTop (4 * q + 16),
    (power_tendsto (show 0 < α by linarith)).eventually_ge_atTop 2]
    with n f₁ f₂ f₂' f₃ f₄ f₅ f₅' hx1 f₆ f₇ f₈ f₉ f₁₀
  intro z p hz hz2 hzq hp₀ hp₁ hscale
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast (by omega : 16 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hzx := scale_relation hn1 hz hαβ hz2
  have hg : p * (1 - p) * topIndex t q n = (z ^ 2)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    linarith
  obtain ⟨hS, hper, hdr1⟩ := scheme_of_large htq (by omega) hp₀ hp₁ hz hx1 hzx hscale hk1 hC₀
    f₁ f₂' f₃ f₄ f₆
  obtain ⟨hr0, hr⟩ := rest_small (P := P) hn1 hz hx1 hzx hk1 hkβ f₂ f₅' f₆
  have hsmall : (n : ℝ) ^ (-(P + 1)) ≤ (n : ℝ) ^ (-P) / 16 := by
    rw [show -(P + 1) = -P + -1 by ring, Real.rpow_add hn0, Real.rpow_neg_one,
      div_eq_mul_inv]
    gcongr
  have hPone : (n : ℝ) ^ (-P) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hPpos : 0 < (n : ℝ) ^ (-P) := by positivity
  refine ⟨hS, hper, ?_, by linarith, ?_⟩
  · rw [hg, one_le_inv₀ (by positivity)]
    refine hz2.trans ?_
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact f₁₀
  · have hNn : (n.choose t : ℝ) ≤ (n : ℝ) ^ (t : ℝ) := by
      rw [Real.rpow_natCast]; exact choose_le_pow_real n t
    have h := error_of_large (p := p) (y := (n : ℝ) ^ (-(P + 1))) hx1 hz hzx hK hA hg (by
        calc Real.log (z ^ 2)⁻¹ ≤ Real.log ((n : ℝ) ^ q) := Real.log_le_log (by positivity) hzq
          _ = q * Real.log n := Real.log_pow _ _
          _ ≤ q * (n : ℝ) ^ β := by
              rw [one_mul] at f₇
              gcongr)
      hS.drift_nonneg hdr1 f₅ hr0 hr (by linarith) (by
        calc (n.choose t : ℝ) * Real.exp (-(n : ℝ) ^ β) ≤
              (n : ℝ) ^ (t : ℝ) * (n : ℝ) ^ (-(P + 1 + t)) := by gcongr
          _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring)
    linarith

end

end DesignCount
