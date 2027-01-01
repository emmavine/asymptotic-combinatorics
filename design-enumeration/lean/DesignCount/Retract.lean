module

public import Mathlib

@[expose] public section

/-!
# A periodic cutoff and a determinant

`exists_cutoff` gives periodic functions of class `C¹` on the line which are the identity near `0`
and small everywhere, with a derivative bounded independently of the scale. `det_columns` compares
`det (1 + M D)` with `det (1 + M)` when the diagonal matrix `D` differs from `1` in few places.
-/

namespace DesignCount

open Finset Filter Topology Matrix

noncomputable section

/-! ## The cutoff -/

/-- The model function: the identity near `0`, zero far away. -/
theorem exists_model : ∃ (f : ℝ → ℝ) (C : ℝ), 0 < C ∧ ContDiff ℝ 1 f ∧ (∀ x, |f x| ≤ 2) ∧
    (∀ x, |deriv f x| ≤ C) ∧ (∀ x, |x| < 3 / 2 → f x = x) ∧ ∀ x, 2 ≤ |x| → f x = 0 := by
  let η : ContDiffBump (0 : ℝ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  have h₁ : ContDiff ℝ 1 fun x => x * η x := contDiff_id.mul η.contDiff
  have h₀ : ∀ x : ℝ, 2 ≤ |x| → x * η x = 0 := fun x hx => by
    rw [η.zero_of_le_dist (by simpa [Real.dist_eq] using hx), mul_zero]
  have hs : HasCompactSupport fun x => x * η x := η.hasCompactSupport.mul_left
  obtain ⟨C, hC⟩ := (h₁.continuous_deriv le_rfl).bounded_above_of_compact_support hs.deriv
  refine ⟨_, |C| + 1, by positivity, h₁, fun x => ?_, fun x => ?_, fun x hx => ?_, h₀⟩
  · rcases le_or_gt 2 |x| with h | h
    · rw [h₀ x h]; simp
    · rw [abs_mul, abs_of_nonneg (η.nonneg (x := x))]
      nlinarith [abs_nonneg x, η.le_one (x := x), η.nonneg (x := x)]
  · have := hC x
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C]
  · change x * η x = x
    rw [η.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx.le), mul_one]

theorem round_near {y : ℝ} {m : ℤ} (h : |y - m| < 1 / 2) : round y = m := by
  have h₁ := abs_sub_round y
  have h₂ : |((round y - m : ℤ) : ℝ)| < 1 := by
    push_cast
    have : (round y : ℝ) - m = (y - m) - (y - round y) := by ring
    rw [this]
    exact (abs_sub _ _).trans_lt (by linarith)
  have h₃ : |round y - m| < 1 := by exact_mod_cast h₂
  have := Int.abs_lt_one_iff.mp h₃
  omega

/-- **Periodic cutoff.** -/
theorem exists_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ l r : ℝ, 0 < l → 0 < r → 8 * r ≤ l →
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ (∀ x (m : ℤ), χ (x + m * l) = χ x) ∧ (∀ x, |χ x| ≤ 2 * r) ∧
      (∀ x, |deriv χ x| ≤ C) ∧ ∀ x, |x| ≤ r → χ x = x ∧ deriv χ x = 1 := by
  obtain ⟨f, C, hC, hf, hf2, hfd, hf1, hf0⟩ := exists_model
  refine ⟨C, hC, fun l r hl hr hlr => ?_⟩
  let F : ℝ → ℝ := fun x => r * f (r⁻¹ * (x - l * round (x / l)))
  have near : ∀ (m : ℤ) (x₀ : ℝ), |x₀ - l * m| < l / 2 →
      F =ᶠ[𝓝 x₀] fun x => r * f (r⁻¹ * (x - l * m)) := by
    intro m x₀ h
    have : ∀ᶠ x in 𝓝 x₀, |x - l * m| < l / 2 :=
      (by fun_prop : Continuous fun x => |x - l * m|).continuousAt.eventually_lt_const h
    filter_upwards [this] with x hx
    have hr : round (x / l) = m := by
      refine round_near ?_
      have : x / l - m = (x - l * m) / l := by field_simp
      rw [this, abs_div, abs_of_pos hl, div_lt_iff₀ hl]
      linarith
    simp only [F, hr]
  have far : ∀ x₀ : ℝ, l / 2 ≤ |x₀ - l * round (x₀ / l)| → F =ᶠ[𝓝 x₀] fun _ => 0 := by
    intro x₀ h
    have hev : ∀ᶠ x in 𝓝 x₀, |x - x₀| < l / 4 := by
      have := Metric.ball_mem_nhds x₀ (show 0 < l / 4 by positivity)
      filter_upwards [this] with x hx
      simpa [Real.dist_eq] using hx
    filter_upwards [hev] with x hx
    have h₁ : |x₀ - l * round (x₀ / l)| ≤ |x₀ - l * round (x / l)| := by
      have h₂ := round_le (x₀ / l) (round (x / l))
      have e : ∀ m : ℤ, |x₀ - l * m| = l * |x₀ / l - m| := fun m => by
        rw [← abs_of_pos hl, ← abs_mul, abs_of_pos hl]; congr 1; field_simp
      rw [e, e]
      exact mul_le_mul_of_nonneg_left h₂ hl.le
    have h₃ : l / 4 ≤ |x - l * round (x / l)| := by
      have := abs_sub_abs_le_abs_sub (x₀ - l * round (x / l)) (x - l * round (x / l))
      have e : x₀ - l * round (x / l) - (x - l * round (x / l)) = -(x - x₀) := by ring
      rw [e, abs_neg] at this
      linarith
    simp only [F]
    rw [hf0, mul_zero]
    rw [abs_mul, abs_inv, abs_of_pos hr, le_inv_mul_iff₀ hr]
    linarith
  have hder : ∀ m : ℤ, ∀ x : ℝ, HasDerivAt (fun x => r * f (r⁻¹ * (x - l * m)))
      (deriv f (r⁻¹ * (x - l * m))) x := by
    intro m x
    have h₁ : HasDerivAt (fun x => r⁻¹ * (x - l * m)) r⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const (l * m)).const_mul r⁻¹
    have h₂ := ((hf.differentiable one_ne_zero (r⁻¹ * (x - l * m))).hasDerivAt.comp x h₁).const_mul r
    refine h₂.congr_deriv ?_
    field_simp
  refine ⟨F, contDiff_iff_contDiffAt.mpr fun x₀ => ?_, fun x m => ?_, fun x => ?_, fun x => ?_,
    fun x hx => ?_⟩
  · rcases lt_or_ge |x₀ - l * round (x₀ / l)| (l / 2) with h | h
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (near _ _ h)
      exact (contDiff_const.mul (hf.comp (by fun_prop))).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (far _ h)
  · have : (x + m * l) / l = x / l + m := by field_simp
    simp only [F]
    rw [this, round_add_intCast]
    congr 2
    push_cast; ring
  · simp only [F]
    rw [abs_mul, abs_of_pos hr, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf2 _) hr.le
  · rcases lt_or_ge |x - l * round (x / l)| (l / 2) with h | h
    · rw [(near _ _ h).deriv_eq, (hder _ x).deriv]; exact hfd _
    · rw [(far _ h).deriv_eq, deriv_const, abs_zero]; exact hC.le
  · have h₀ : |x - l * (0 : ℤ)| < l / 2 := by simp; linarith
    have h₁ : |r⁻¹ * (x - l * (0 : ℤ))| ≤ 1 := by
      simp only [Int.cast_zero, mul_zero, sub_zero]
      rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr]; linarith
    constructor
    · rw [(near 0 x h₀).eq_of_nhds, hf1 _ (by linarith)]
      simp; field_simp
    · rw [(near 0 x h₀).deriv_eq, (hder 0 x).deriv]
      have : f =ᶠ[𝓝 (r⁻¹ * (x - l * (0 : ℤ)))] id := by
        have h₂ : ∀ᶠ y in 𝓝 (r⁻¹ * (x - l * (0 : ℤ))), |y| < 3 / 2 :=
          continuous_abs.continuousAt.eventually_lt_const (by linarith)
        filter_upwards [h₂] with y hy using hf1 y hy
      rw [this.deriv_eq, deriv_id]

/-! ## Determinants -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A determinant is at most the product of the sums of absolute values in the columns. -/
theorem det_le_columns (A : Matrix ι ι ℂ) : ‖A.det‖ ≤ ∏ j, ∑ i, ‖A i j‖ := by
  rw [det_apply, prod_univ_sum, Fintype.piFinset_univ]
  refine (norm_sum_le _ _).trans ?_
  have h₁ : ∀ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ = ∏ i, ‖A (σ i) i‖ := by
    intro σ
    rw [← norm_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [sum_congr rfl fun σ _ => h₁ σ]
  have h₂ := sum_image (s := (univ : Finset (Equiv.Perm ι))) (g := fun σ : Equiv.Perm ι => (σ : ι → ι))
    (f := fun f : ι → ι => ∏ i, ‖A (f i) i‖) fun σ _ τ _ h => Equiv.coe_fn_injective h
  rw [← h₂]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    prod_nonneg fun _ _ => norm_nonneg _

theorem columns_mulVec {M : Matrix ι ι ℂ} {s : ℝ} (h : ∀ j, ∑ i, ‖M i j‖ ≤ s) (u : ι → ℂ) :
    ∑ i, ‖(M *ᵥ u) i‖ ≤ s * ∑ j, ‖u j‖ := by
  calc ∑ i, ‖(M *ᵥ u) i‖ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖u j‖ := by
        refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_mul]
    _ = ∑ j, (∑ i, ‖M i j‖) * ‖u j‖ := by
        rw [sum_comm]; exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm
    _ ≤ ∑ j, s * ‖u j‖ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)
    _ = _ := (mul_sum _ _ _).symm

/-- **Changing few columns.** -/
theorem det_columns {M : Matrix ι ι ℂ} {s C : ℝ} (h : ∀ j, ∑ i, ‖M i j‖ ≤ s) (hs : 2 * s ≤ 1)
    (hC : 0 ≤ C) (hsC : 2 * (1 + C) * s ≤ 1) (D : ι → ℂ) (hD : ∀ j, ‖D j‖ ≤ C) (F : Finset ι)
    (hF : ∀ j ∉ F, D j = 1) :
    ‖(1 + M * diagonal D).det‖ ≤ 2 ^ F.card * ‖(1 + M).det‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.eq_empty_of_isEmpty F]
  have hs0 : 0 ≤ s := (sum_nonneg fun _ _ => norm_nonneg _).trans (h (Classical.arbitrary ι))
  have inv : ∀ u : ι → ℂ, ∑ i, ‖u i‖ ≤ 2 * ∑ i, ‖((1 + M) *ᵥ u) i‖ := by
    intro u
    have h₁ := columns_mulVec h u
    have h₂ : ∑ i, ‖u i‖ ≤ ∑ i, (‖((1 + M) *ᵥ u) i‖ + ‖(M *ᵥ u) i‖) := by
      refine sum_le_sum fun i _ => ?_
      have : u i = ((1 + M) *ᵥ u) i - (M *ᵥ u) i := by rw [add_mulVec, one_mulVec]; simp
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    rw [sum_add_distrib] at h₂
    have h₃ : 0 ≤ ∑ i, ‖u i‖ := sum_nonneg fun _ _ => norm_nonneg _
    nlinarith
  have hdet : (1 + M).det ≠ 0 := by
    intro h₀
    obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_zero_iff.mpr h₀
    have := inv v
    rw [hv'] at this
    simp only [Pi.zero_apply, norm_zero, sum_const_zero, mul_zero] at this
    refine hv (funext fun i => norm_le_zero_iff.mp ?_)
    exact (single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans this
  set K : Matrix ι ι ℂ := (1 + M)⁻¹ * (M * diagonal fun j => 1 - D j) with hK
  have hmul : (1 + M) * K = M * diagonal fun j => 1 - D j := by
    rw [hK, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  have hfac : 1 + M * diagonal D = (1 + M) * (1 - K) := by
    rw [Matrix.mul_sub, hmul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, mul_diagonal]
    ring
  have hcol : ∀ j, ∑ i, ‖K i j‖ ≤ if j ∈ F then 1 else 0 := by
    intro j
    have h₁ := inv fun i => K i j
    have h₂ : (1 + M) *ᵥ (fun i => K i j) = fun i => M i j * (1 - D j) := by
      funext i
      have := congrFun (congrFun hmul i) j
      rwa [mul_diagonal] at this
    rw [h₂] at h₁
    simp only [norm_mul, ← sum_mul] at h₁
    split_ifs with hj
    · have h₃ : ‖1 - D j‖ ≤ 1 + C := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hD j])
      calc _ ≤ _ := h₁
        _ ≤ 2 * (s * (1 + C)) := by
            have := h j
            gcongr
        _ ≤ 1 := by linarith
    · rw [hF j hj, sub_self, norm_zero, mul_zero, mul_zero] at h₁
      exact h₁
  rw [hfac, det_mul, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((det_le_columns _).trans ?_) (norm_nonneg _)
  calc ∏ j, ∑ i, ‖(1 - K) i j‖ ≤ ∏ j, if j ∈ F then (2 : ℝ) else 1 := by
        refine Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) fun j _ => ?_
        calc ∑ i, ‖(1 - K) i j‖ ≤ ∑ i, (‖(1 : Matrix ι ι ℂ) i j‖ + ‖K i j‖) :=
              sum_le_sum fun i _ => by rw [Matrix.sub_apply]; exact norm_sub_le _ _
          _ = 1 + ∑ i, ‖K i j‖ := by
              rw [sum_add_distrib]
              congr 1
              rw [sum_eq_single j (fun i _ hij => by simp [one_apply, hij]) (by simp)]
              simp
          _ ≤ _ := by
              have := hcol j
              split_ifs with hj <;> simp only [hj, if_true, if_false] at this <;> linarith
    _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]

end

end DesignCount
