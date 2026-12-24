module

public import MultiIndex.Defs

/-!
# The function `g(x) = 1 + (1 - x) log (1 - x) / x = ∑ x^(m+1) / ((m+1)(m+2))`

Monotonicity and convexity of the exponent `Lam` on the ranges where they are needed.
-/

@[expose] public section

open Filter Topology Finset

namespace MultiIndex

/-- The coefficients of the series. -/
noncomputable def cf (m : ℕ) : ℝ := 1 / (((m:ℝ) + 1) * (m + 2))

lemma cf_pos (m : ℕ) : 0 < cf m := by unfold cf; positivity

lemma sum_cf (N : ℕ) : ∑ m ∈ range N, cf m = 1 - 1 / ((N:ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; unfold cf; push_cast; field_simp; ring

lemma gg_one : gg 1 = 1 := by unfold gg; simp

lemma hasSum_gg {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : HasSum (fun m => cf m * x ^ (m + 1)) (gg x) := by
  rcases h1.lt_or_eq with h1 | rfl
  · have hL := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_pos h0])
    set L := -Real.log (1 - x) with hLdef
    have h2 : HasSum (fun m : ℕ => x ^ (m + 1 + 1) / ((m + 1 : ℕ) + 1 : ℝ)) (L - x) := by
      have := (hasSum_nat_add_iff' (f := fun m : ℕ => x ^ (m + 1) / ((m:ℝ) + 1)) 1).2 hL
      simpa using this
    have h3 := hL.sub (h2.mul_left x⁻¹)
    convert h3 using 1
    · ext m
      unfold cf
      push_cast
      field_simp
      ring
    · unfold gg
      rw [show Real.log (1 - x) = -L by rw [hLdef]; ring]
      field_simp
      ring
  · rw [gg_one, hasSum_iff_tendsto_nat_of_nonneg fun m => by have := cf_pos m; positivity]
    simp only [one_pow, mul_one, sum_cf]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

lemma gg_mono {x y : ℝ} (h0 : 0 < x) (hxy : x ≤ y) (h1 : y ≤ 1) : gg x ≤ gg y :=
  hasSum_le (fun m => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hxy _) (cf_pos m).le)
    (hasSum_gg h0 (hxy.trans h1)) (hasSum_gg (h0.trans_le hxy) h1)

lemma hasSum_cf : HasSum cf 1 := by
  have := hasSum_gg one_pos le_rfl
  simpa [gg_one] using this

lemma gg_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : gg x ≤ x := by
  have h := hasSum_cf.mul_right x
  rw [one_mul] at h
  refine hasSum_le (fun m => mul_le_mul_of_nonneg_left ?_ (cf_pos m).le) (hasSum_gg h0 h1) h
  exact pow_le_of_le_one h0.le h1 (by omega)

lemma le_gg {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : x / 2 ≤ gg x := by
  have h := (hasSum_gg h0 h1).summable.sum_le_tsum {0} fun m _ => by
    have := cf_pos m; positivity
  rw [(hasSum_gg h0 h1).tsum_eq, sum_singleton] at h
  refine le_trans (le_of_eq ?_) h
  unfold cf; norm_num; ring

lemma gg_nonneg {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : 0 ≤ gg x :=
  (hasSum_gg h0 h1).nonneg fun m => by have := cf_pos m; positivity

lemma gg_half : gg (1 / 2) = 1 - Real.log 2 := by
  unfold gg
  rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
  field_simp
  ring

/-- The value of the exponent at `τ = 1` gives the constant `e^{k-2}`. -/
lemma Lam_one_one (k : ℕ) : Lam k 1 1 = k - 2 := by
  unfold Lam
  rw [div_one, gg_one, show (1:ℝ) / (2 * 1) = 1 / 2 by norm_num, gg_half, Real.log_one]
  ring

/-- In the first stage the exponent is convex. -/
lemma convex_first {k : ℕ} (hk : 3 ≤ k) {ρ : ℝ} (h0 : 0 < ρ) :
    ConvexOn ℝ (Set.Icc ρ 1) (Lam k 1) := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hs : ∀ x ∈ Set.Icc ρ 1, HasSum
      (fun m => cf m * (((k:ℝ) - 2) - (1 / 2) ^ (m + 1)) * x ^ (m + 1))
      ((k - 2) * gg x - gg (x / 2)) := by
    intro x hx
    have hx0 : 0 < x := h0.trans_le hx.1
    have a1 := (hasSum_gg hx0 hx.2).mul_left ((k:ℝ) - 2)
    have a2 := hasSum_gg (x := x / 2) (by positivity) (by linarith [hx.2])
    convert a1.sub a2 using 1
    ext m
    rw [div_eq_mul_one_div x 2, mul_pow]; ring
  have hcoef : ∀ m : ℕ, 0 ≤ cf m * (((k:ℝ) - 2) - (1 / 2) ^ (m + 1)) := fun m => by
    have : ((1:ℝ) / 2) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_nonneg (cf_pos m).le (by linarith)
  have hH : ConvexOn ℝ (Set.Icc ρ 1) fun x => (k - 2) * gg x - gg (x / 2) := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have hz := (convex_Icc ρ 1) hx hy ha hb hab
    refine hasSum_le (fun m => ?_) (hs _ hz) (((hs x hx).mul_left a).add ((hs y hy).mul_left b))
    have := (convexOn_pow (𝕜 := ℝ) (m + 1)).2 (h0.le.trans hx.1) (h0.le.trans hy.1) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have h2 := mul_le_mul_of_nonneg_left this (hcoef m)
    linarith
  have hlog : ConvexOn ℝ (Set.Icc ρ 1) fun x => -Real.log x :=
    (strictConcaveOn_log_Ioi.concaveOn.neg).subset (fun x hx => h0.trans_le hx.1) (convex_Icc _ _)
  have hsum := (hlog.add hH).add_const (1 - Real.log 2)
  refine hsum.congr fun x hx => ?_
  simp only [Pi.add_apply]
  unfold Lam
  rw [Real.log_one, div_one, mul_one]
  ring

theorem firstStage : FirstStage := by
  intro k ρ hk h0 h1 τ hτ
  have h := (convex_first hk h0).le_max_of_mem_Icc (Set.left_mem_Icc.2 h1)
    (Set.right_mem_Icc.2 h1) hτ
  rwa [Lam_one_one, max_comm] at h

theorem otherStages : OtherStages := by
  intro k ρ ρ' hk h0 h1 h2 h3 τ hτ
  have hρ : 0 < ρ := h0.trans_le h1
  have hτ0 : 0 < τ := h0.trans_le hτ.1
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have q : ∀ x, 0 < x → x ≤ ρ → HasSum
      (fun m => cf m * (1 - (k - 1) * ρ ^ (m + 1)) * (x / ρ) ^ (m + 1))
      (gg (x / ρ) - (k - 1) * gg x) := by
    intro x hx hxρ
    have a1 := hasSum_gg (x := x / ρ) (by positivity) ((div_le_one hρ).2 hxρ)
    have a2 := (hasSum_gg hx (hxρ.trans h2)).mul_left ((k:ℝ) - 1)
    convert a1.sub a2 using 1
    ext m
    rw [div_pow]; field_simp
  have hcoef : ∀ m : ℕ, 0 ≤ cf m * (1 - ((k:ℝ) - 1) * ρ ^ (m + 1)) := fun m => by
    have : ρ ^ (m + 1) ≤ ρ := pow_le_of_le_one hρ.le h2 (by omega)
    have := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ k - 1)
    exact mul_nonneg (cf_pos m).le (by linarith)
  have b1 : gg (ρ' / ρ) - (k - 1) * gg ρ' ≤ gg (τ / ρ) - (k - 1) * gg τ :=
    hasSum_le (fun m => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hτ.1 hρ.le) _) (hcoef m)) (q ρ' h0 h1) (q τ hτ0 hτ.2)
  have b2 : gg (ρ' / (2 * ρ)) ≤ gg (τ / (2 * ρ)) :=
    gg_mono (by positivity) (div_le_div_of_nonneg_right hτ.1 (by positivity))
      ((div_le_one (by positivity)).2 (by linarith [hτ.2]))
  have b3 := Real.log_le_log h0 hτ.1
  unfold Lam
  linarith

/-- The exponent increases with `ρ`. -/
lemma Lam_mono (k : ℕ) {ρ ρ' τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ ρ) (h2 : ρ ≤ ρ') :
    Lam k ρ τ ≤ Lam k ρ' τ := by
  have hρ : 0 < ρ := h0.trans_le h1
  have hρ' : 0 < ρ' := hρ.trans_le h2
  have b1 : gg (τ / ρ') ≤ gg (τ / ρ) :=
    gg_mono (by positivity) (div_le_div_of_nonneg_left h0.le hρ h2) ((div_le_one hρ).2 h1)
  have b2 : gg (τ / (2 * ρ')) ≤ gg (τ / (2 * ρ)) :=
    gg_mono (by positivity) (div_le_div_of_nonneg_left h0.le (by positivity) (by linarith))
      ((div_le_one (by positivity)).2 (by linarith))
  have b3 := Real.log_le_log hρ h2
  unfold Lam
  linarith

end MultiIndex
