module

public import DesignCount.Thresholds
public import DesignCount.Parameter

@[expose] public section

/-!
# The constant as a function of the scale

The constant of the normal form is holomorphic and even in the scale `z`, vanishes at `0`, and its
real part is at most a constant times the number of variables on a disc of radius `2 ρ^(-8)`. So
it is approximated by its Taylor polynomials (`logConst_taylor`).
-/

namespace DesignCount

open Metric Set Filter Topology Finset

noncomputable section

/-- Taylor approximation of a function with bounded real part. -/
theorem taylor_bound {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hF : DifferentiableOn ℂ F (ball 0 R)) (h₀ : F 0 = 0) (hre : ∀ z ∈ ball (0 : ℂ) R, (F z).re ≤ M)
    (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R / 4) :
    ‖F z - ∑ j ∈ range m, (j.factorial : ℂ)⁻¹ * iteratedDeriv j F 0 * z ^ j‖ ≤
      4 * M * (2 * ‖z‖ / R) ^ m := by
  have hR2 : 0 < R / 2 := by positivity
  have hsub : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hb : ∀ w ∈ closedBall (0 : ℂ) (R / 2), ‖F w‖ ≤ 2 * M := by
    intro w hw
    have h₁ := Complex.borelCaratheodory_zero hM hF (fun y hy => hre y hy) hR (hsub hw) h₀
    have h₂ := mem_closedBall_zero_iff.mp hw
    refine h₁.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hcoef : ∀ j, ‖(j.factorial : ℂ)⁻¹ * iteratedDeriv j F 0‖ ≤ 2 * M / (R / 2) ^ j := by
    intro j
    have hd : DiffContOnCl ℂ F (ball 0 (R / 2)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hR2.ne']
      exact hF.mono hsub
    have h₁ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR2 hd
      fun w hw => hb w (sphere_subset_closedBall hw)
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    exact h₁.trans (le_of_eq (by ring))
  set y := 2 * ‖z‖ / R with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by rw [hy, div_le_iff₀ hR]; linarith
  have hterm : ∀ j, ‖(j.factorial : ℂ)⁻¹ * iteratedDeriv j F 0 * z ^ j‖ ≤ 2 * M * y ^ j := by
    intro j
    rw [norm_mul, norm_pow]
    calc _ ≤ 2 * M / (R / 2) ^ j * ‖z‖ ^ j := by gcongr; exact hcoef j
      _ = _ := by rw [hy, div_mul_eq_mul_div, mul_div_assoc, ← div_pow]; congr 2; field_simp
  have hsum : HasSum (fun j : ℕ => (j.factorial : ℂ)⁻¹ * iteratedDeriv j F 0 * z ^ j) (F z) := by
    have h₁ := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := R) (f := F) hF (z := z)
      (mem_ball_zero_iff.mpr (by linarith))
    refine h₁.congr_fun fun j => ?_
    simp only [smul_eq_mul, sub_zero]; ring
  have hgeo : Summable fun j : ℕ => 2 * M * y ^ (j + m) := by
    have := (summable_geometric_of_lt_one hy0 (by linarith)).mul_left (2 * M * y ^ m)
    refine this.congr fun j => ?_
    rw [pow_add]; ring
  have htail := (hasSum_nat_add_iff' m).mpr hsum
  rw [← htail.tsum_eq]
  refine (tsum_of_norm_bounded hgeo.hasSum fun j => hterm (j + m)).trans ?_
  have e : ∀ j : ℕ, 2 * M * y ^ (j + m) = 2 * M * y ^ m * y ^ j := fun j => by rw [pow_add]; ring
  simp only [e]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hy0 (by linarith)]
  have h₂ : (1 - y)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc 2 * M * y ^ m * (1 - y)⁻¹ ≤ 2 * M * y ^ m * 2 := by gcongr
    _ = _ := by ring

variable {t q n k : ℕ} {p : ℝ}

/-- The remainder is holomorphic in both variables. -/
theorem remainder_joint (h₀ : 0 < p) (h₁ : p < 1) (htq : t ≤ q) {Z ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : Z * (q.choose t * ρ) ≤ 1) :
    DifferentiableOn ℂ (fun P : ℂ × (Blocks t n → ℂ) => remainder t q n p P.1 P.2)
      (dom (Blocks t n → ℂ) Z ρ) := by
  have hl : ∀ B : Blocks q n, Differentiable ℂ fun P : ℂ × (Blocks t n → ℂ) => lineSum P.2 B := by
    intro B
    have : Differentiable ℂ fun y : Blocks t n → ℂ => lineSum y B := by
      simp only [← line_apply]; exact (line (t := t) B).differentiable
    exact this.comp differentiable_snd
  refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun B _ => ?_) _
  refine ((hl B).pow 2).differentiableOn.mul ?_
  refine (quot_differentiableOn h₀.le h₁.le).comp
    (differentiable_fst.mul (hl B)).differentiableOn fun P hP => ?_
  refine mem_ball_zero_iff.mpr (scaled_line (ρ := ρ) ?_ hP.2 htq B)
  refine le_trans ?_ h
  have := (mem_ball_zero_iff.mp hP.1).le
  gcongr

theorem Small.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℂ) → ℂ} {ρ ε ε' : ℝ}
    (h : Small f ρ ε) (hε : ε ≤ ε') : Small f ρ ε' :=
  ⟨h.diff, fun x hx a => (h.partials x hx a).trans hε⟩

theorem logConst_even (t q n k : ℕ) (p : ℝ) (z : ℂ) :
    logConst t q n k p (-z) = logConst t q n k p z := by
  have h : remainder t q n p (-z) = fun x => remainder t q n p z (-x) := by
    funext x
    have : ∀ B : Blocks q n, lineSum (-x) B = -lineSum x B := fun B => by
      rw [← line_apply, map_neg, line_apply]
    simp only [remainder, this, neg_sq, neg_mul, mul_neg]
  rw [logConst, h, constant_reflect, logConst]

theorem logConst_zero (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : logConst t q n k p 0 = 0 := by
  have h : remainder t q n p 0 = 0 := by
    funext x; simp [remainder, quot_zero h₀ h₁]
  rw [logConst, h, constant_zero]

/-- Odd derivatives vanish. -/
theorem logConst_odd {j : ℕ} (hj : Odd j) : iteratedDeriv j (logConst t q n k p) 0 = 0 := by
  have h := iteratedDeriv_comp_neg j (logConst t q n k p) 0
  have e : (fun z => logConst t q n k p (-z)) = logConst t q n k p :=
    funext (logConst_even t q n k p)
  rw [e, hj.neg_one_pow, neg_zero, neg_smul, one_smul] at h
  have h₂ : (2 : ℂ) * iteratedDeriv j (logConst t q n k p) 0 = 0 := by linear_combination h
  exact (mul_eq_zero.mp h₂).resolve_left two_ne_zero

/-- **The constant is holomorphic, with bounded real part.** -/
theorem logConst_disc (h₀ : 0 < p) (h₁ : p < 1) (htq : t < q) (hn : 4 * q ≤ n) (hk : 1 ≤ k)
    {Z ρ : ℝ} (hZ : 0 < Z) (hρ : 0 < ρ) (region : Z * (q.choose t * ρ) ≤ 1)
    (step : 4 * (inverseConst t q t * sizeR t q Z ρ) ≤ ρ / (4 * k))
    (hrate : rate t q k Z ρ ≤ 1) (htilt : 2 * tilt t q k Z ρ ≤ 1)
    (hdrift : drift t q k Z ρ ≤ 1) (hsize : sizeR t q Z ρ ≤ 1) :
    DifferentiableOn ℂ (logConst t q n k p) (ball 0 Z) ∧
      ∀ z ∈ ball (0 : ℂ) Z, (logConst t q n k p z).re ≤ n.choose t * (q.choose t + 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hd := topIndex_pos (n := n) htq (by omega)
  have hF := frame_designs (n := n) htq hn
  have hs0 : 0 ≤ sizeR t q Z ρ := by unfold sizeR; positivity
  have hδ : 0 < ρ / (4 * k) := by positivity
  have hsm : ∀ z ∈ ball (0 : ℂ) Z, Small (remainder t q n p z) ρ (sizeR t q Z ρ) := by
    intro z hz
    have hz' := (mem_ball_zero_iff.mp hz).le
    refine (remainder_small h₀ h₁ htq.le hd (z := z) (ρ := ρ) (le_trans (by gcongr) region)).mono ?_
    unfold sizeR; gcongr
  have hL := spreadBound_nonneg t q
  have hrad : 2 * k * (ρ / (4 * k)) < ρ := by
    have : 2 * k * (ρ / (4 * k)) = ρ / 2 := by field_simp; norm_num
    linarith
  refine ⟨constant_differentiable hF (remainder_joint h₀ h₁ htq.le hρ.le region) hsm hs0 hδ step hL
    hrate k hrad, fun z hz => ?_⟩
  have N := normal_iterate hF (hsm z hz) hs0 hδ step hL hrate k
  set T := warp (signWeight t n) (vector t q n) (form t q n) (remainder t q n p z) k with hT
  have hx : (0 : Blocks t n → ℂ) ∈ ball (0 : Blocks t n → ℂ) (ρ - 2 * k * (ρ / (4 * k))) :=
    mem_ball_self (by linarith)
  have hid := N.identity 0 hx
  have hid' : Complex.exp (-(1 / 2) * form t q n (T 0) (T 0) + remainder t q n p z (T 0)) *
      (fderiv ℂ T 0).det = Complex.exp (logConst t q n k p z) := by
    rw [hid]; congr 1; simp [logConst, constant]
  have hNn : (0 : ℝ) ≤ n.choose t := Nat.cast_nonneg _
  have hT0 : ‖T 0‖ ≤ 1 := by
    have := N.close 0 hx
    rw [sub_zero] at this
    exact this.trans hdrift
  have hsumT : ∑ a, ‖T 0 a‖ ≤ n.choose t := by
    calc ∑ a, ‖T 0 a‖ ≤ ∑ _a : Blocks t n, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => (norm_le_pi_norm _ a).trans hT0
      _ = _ := by rw [sum_const, card_univ, card_blocks, nsmul_eq_mul, mul_one]
  have b₁ : ‖form t q n (T 0) (T 0)‖ ≤ q.choose t * n.choose t := by
    refine (hF.size _ _).trans ?_
    have hb := hF.cB_nonneg
    calc _ ≤ (q.choose t : ℝ) * n.choose t * 1 := by gcongr
      _ = _ := mul_one _
  have b₂ : ‖remainder t q n p z (T 0)‖ ≤ n.choose t := by
    have hb : ∀ y ∈ ball (0 : Blocks t n → ℂ) ρ, ‖fderiv ℂ (remainder t q n p z) y‖ ≤
        n.choose t := by
      intro y hy
      refine ContinuousLinearMap.opNorm_le_bound _ hNn fun u => ?_
      refine (apply_le_sum _ ((hsm z hz).partials y hy) u).trans ?_
      calc sizeR t q Z ρ * ∑ a, ‖u a‖ ≤ 1 * ∑ _a : Blocks t n, ‖u‖ := by
            gcongr with a; exact norm_le_pi_norm u a
        _ = _ := by rw [one_mul, sum_const, card_univ, card_blocks, nsmul_eq_mul]
    have h := (convex_ball (0 : Blocks t n → ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (fun y hy => (hsm z hz).diff.differentiableAt (isOpen_ball.mem_nhds hy)) hb
      (mem_ball_self hρ) (N.maps 0 hx)
    rw [remainder_zero, sub_zero, sub_zero] at h
    exact h.trans (mul_le_of_le_one_right hNn hT0)
  have b₃ : ‖(fderiv ℂ T 0).det‖ ≤ Real.exp (n.choose t) := by
    rw [← det_excess]
    refine (det_le_columns _).trans ?_
    calc ∏ j : Blocks t n, ∑ i, ‖(1 + excess T 0) i j‖ ≤ ∏ _j : Blocks t n, Real.exp 1 := by
          refine Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) fun j _ => ?_
          have h₁ : ∑ i, ‖(1 + excess T 0) i j‖ ≤ 1 + tilt t q k Z ρ := by
            calc _ ≤ ∑ i, (‖(1 : Matrix (Blocks t n) (Blocks t n) ℂ) i j‖ + ‖excess T 0 i j‖) :=
                  sum_le_sum fun i _ => by rw [Matrix.add_apply]; exact norm_add_le _ _
              _ = 1 + ∑ i, ‖excess T 0 i j‖ := by
                  rw [sum_add_distrib]
                  congr 1
                  rw [sum_eq_single j (fun i _ hij => by simp [Matrix.one_apply, hij]) (by simp)]
                  simp
              _ ≤ _ := by gcongr; exact N.columns 0 hx j
          linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = _ := by rw [prod_const, card_univ, card_blocks, ← Real.exp_nat_mul, mul_one]
  have hnorm := congrArg norm hid'
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp] at hnorm
  refine Real.exp_le_exp.mp ?_
  rw [← hnorm]
  have b₄ : (-(1 / 2) * form t q n (T 0) (T 0) + remainder t q n p z (T 0)).re ≤
      q.choose t * n.choose t + n.choose t := by
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul]
    have : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    have : 0 ≤ (q.choose t : ℝ) * n.choose t := by positivity
    linarith
  calc _ ≤ Real.exp (q.choose t * n.choose t + n.choose t) * Real.exp (n.choose t) :=
        mul_le_mul (Real.exp_le_exp.mpr b₄) b₃ (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The Taylor coefficients of the constant. -/
def coefC (t q n k : ℕ) (p : ℝ) (j : ℕ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iteratedDeriv j (logConst t q n k p) 0

/-- **Taylor approximation of the constant, for large `n`.** -/
theorem logConst_taylor (htq : t < q) (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p → p < 1 → ∀ (m : ℕ) (z : ℂ), ‖z‖ * ((n : ℝ) ^ β) ^ 8 ≤ 1 / 2 →
      ‖logConst t q n k p z - ∑ j ∈ range m, coefC t q n k p j * z ^ j‖ ≤
        4 * (n.choose t * (q.choose t + 2)) * (‖z‖ * ((n : ℝ) ^ β) ^ 8) ^ m := by
  have hX := power_tendsto hβ
  filter_upwards [hX.eventually_ge_atTop (16 * k * (inverseConst t q t * (4 * (q.choose t : ℝ) ^ 2)) + 1),
    hX.eventually_ge_atTop (rateConst t q k),
    hX.eventually_ge_atTop
      (2 * (1 + 0) * (64 * (k : ℝ) ^ 2 * inverseConst t q t * (q.choose t : ℝ) ^ 2) + 1),
    hX.eventually_ge_atTop (4 * (q.choose t : ℝ) + 4 * period' t q + 2),
    hX.eventually_ge_atTop (4 * (q.choose t : ℝ) ^ 2), hX.eventually_ge_atTop 1,
    spread_small t q hβ, eventually_ge_atTop (4 * q)] with n f₁ f₂ f₃ f₄ f₅ hx1 f₆ hn
  intro p h₀ h₁ m z hz
  set x := (n : ℝ) ^ β with hx
  have hx0 : 0 < x := by linarith
  have hx8 : 0 < x ^ 8 := by positivity
  set Z := 2 / x ^ 8 with hZ
  have hZ0 : 0 < Z := by positivity
  have hZx : Z * x ^ 8 ≤ 2 := by rw [hZ, div_mul_cancel₀ _ hx8.ne']
  obtain ⟨s₁, s₂, s₃, s₄, -, -, s₇⟩ :=
    sizes_of_large htq hZ0 hx1 hZx hk le_rfl f₁ f₂ f₃ f₄ f₆
  have hsz : sizeR t q Z x ≤ 1 := (sizeR_le hZ0 hx1 hZx).trans (by rw [div_le_one hx0]; exact f₅)
  obtain ⟨hdiff, hre⟩ := logConst_disc h₀ h₁ htq hn hk hZ0 hx0 s₁ s₂ s₃ (by linarith) s₇ hsz
  have hNpos : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have key := taylor_bound hZ0 (show (0 : ℝ) < n.choose t * (q.choose t + 2) by positivity) hdiff
    (logConst_zero h₀.le h₁.le) hre m (z := z) (by
      rw [hZ, div_div, le_div_iff₀ (by positivity)]; linarith)
  have e : 2 * ‖z‖ / Z = ‖z‖ * x ^ 8 := by rw [hZ]; field_simp
  rw [e] at key
  exact key

end

end DesignCount
