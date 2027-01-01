module

public import DesignCount.Asymptotic

@[expose] public section

/-!
# The exponential of the constant at a small scale

The comparison of `exp C(z)` with the Gaussian integral of the model function, for `z = x^(-8)`
and `x → ∞` (`exp_asymptotic`).
-/

namespace DesignCount

open Metric Set Filter Topology Finset MeasureTheory

noncomputable section

variable {t q n k : ℕ} {p : ℝ}

/-- Two small factors. -/
theorem two_factors {E X : ℂ} {r a : ℝ} (hE : ‖E‖ ≤ r) (hr : r ≤ 1) (hX : ‖X - 1‖ ≤ a) :
    ‖Complex.exp E * X - 1‖ ≤ 2 * r * (1 + a) + a := by
  have h₁ : ‖Complex.exp E - 1‖ ≤ 2 * r :=
    (Complex.norm_exp_sub_one_le (hE.trans hr)).trans (by linarith)
  have h₂ : ‖X‖ ≤ 1 + a := by
    have := norm_add_le (X - 1) 1
    rw [sub_add_cancel, norm_one] at this
    linarith
  have e : Complex.exp E * X - 1 = (Complex.exp E - 1) * X + (X - 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ hX)
  rw [norm_mul]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)

/-- The mass of the form `energy₀`. -/
def mass₀ (t q n : ℕ) : ℝ := ∫ y : Blocks t n → ℝ, Real.exp (-(energy₀ q y / 2))

theorem energy₀_continuous : Continuous (energy₀ (t := t) (n := n) q) := by
  unfold energy₀
  refine continuous_const.mul (continuous_finsetSum _ fun B _ => ?_)
  refine Continuous.pow ?_ 2
  unfold realSum
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuous_apply a
  · exact continuous_const

/-- The value of the deformed function near the origin. -/
theorem near_value (h₀ : 0 < p) (h₁ : p < 1) {m₀ : ℕ} {x ε KA : ℝ}
    {T : (Blocks t n → ℂ) → Blocks t n → ℂ} {R : (Blocks t n → ℂ) → ℂ} {C₁ : ℂ} {z : ℂ}
    (N : Normal (form t q n) (remainder t q n p z) x (x / 2) ε 1 1 T C₁ R) (hε : 0 ≤ ε)
    (hx : 2 ≤ x) {a r : ℝ} (hr : ε * (n.choose t * (x / 2)) ≤ r) (hr1 : r ≤ 1)
    (happ : ∀ u : Blocks t n → ℂ, ‖u‖ ≤ x → ‖remainder t q n p z u‖ ≤ 1 ∧
      ‖(∑ m ∈ Finset.range m₀, term t q n p m u * z ^ m) -
        Complex.exp (remainder t q n p z u)‖ ≤ a) (ha : 0 ≤ a)
    {y : Blocks t n → ℝ} (hy : ‖y‖ < x / 8) :
    ‖(fderiv ℂ T (up y)).det * model t q n p m₀ z (T (up y)) -
      Complex.exp (C₁ + R 0) * (Real.exp (-(energy₀ q y / 2)) : ℂ)‖ ≤
      Real.exp (C₁ + R 0).re * (2 * r * (1 + 3 * a) + 3 * a) * Real.exp (-(energy₀ q y / 2)) := by
  have hyb : up y ∈ ball (0 : Blocks t n → ℂ) (x / 2) := by
    rw [mem_ball_zero_iff, up_norm]; linarith
  have h0b : (0 : Blocks t n → ℂ) ∈ ball (0 : Blocks t n → ℂ) (x / 2) := mem_ball_self (by linarith)
  set u := T (up y) with hu
  have hun : ‖u‖ ≤ x := by
    have h₂ := N.close _ hyb
    have h₃ := norm_add_le (u - up y) (up y)
    rw [sub_add_cancel, up_norm] at h₃
    linarith
  obtain ⟨b₁, b₂⟩ := happ u hun
  set ω := remainder t q n p z u
  set Pz := ∑ m ∈ Finset.range m₀, term t q n p m u * z ^ m with hPz
  have hid := N.identity _ hyb
  rw [form_up] at hid
  set E := R (up y) - R 0 with hE
  have hEn : ‖E‖ ≤ r := by
    have hb : ∀ w ∈ ball (0 : Blocks t n → ℂ) (x / 2), ‖fderiv ℂ R w‖ ≤ ε * n.choose t := by
      intro w hw
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      refine (apply_le_sum _ (N.small.partials w hw) v).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hε
      calc ∑ a, ‖v a‖ ≤ ∑ _a : Blocks t n, ‖v‖ := sum_le_sum fun a _ => norm_le_pi_norm v a
        _ = _ := by rw [sum_const, card_univ, card_blocks, nsmul_eq_mul]
    have h := (convex_ball (0 : Blocks t n → ℂ) (x / 2)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (fun w hw => N.small.diff.differentiableAt (isOpen_ball.mem_nhds hw)) hb h0b hyb
    rw [sub_zero] at h
    refine h.trans (le_trans ?_ hr)
    have h₁ := (mem_ball_zero_iff.mp hyb).le
    calc _ ≤ ε * n.choose t * (x / 2) := by gcongr
      _ = _ := by ring
  have hX : ‖Pz * Complex.exp (-ω) - 1‖ ≤ 3 * a := by
    have e : Pz * Complex.exp (-ω) - 1 = (Pz - Complex.exp ω) * Complex.exp (-ω) := by
      rw [sub_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [e, norm_mul]
    have h₂ : ‖Complex.exp (-ω)‖ ≤ 3 := by
      rw [Complex.norm_exp]
      have h₅ : (-ω).re ≤ 1 := (Complex.re_le_norm _).trans ((norm_neg ω).trans_le b₁)
      have h₆ := Real.exp_le_exp.mpr h₅
      linarith [Real.exp_one_lt_d9]
    calc _ ≤ a * 3 := mul_le_mul b₂ h₂ (norm_nonneg _) ha
      _ = _ := by ring
  have key := two_factors hEn hr1 hX
  have e : (fderiv ℂ T (up y)).det * model t q n p m₀ z u -
      Complex.exp (C₁ + R 0) * (Real.exp (-(energy₀ q y / 2)) : ℂ) =
      Complex.exp (C₁ + R 0) * (Real.exp (-(energy₀ q y / 2)) : ℂ) *
        (Complex.exp E * (Pz * Complex.exp (-ω)) - 1) := by
    have h₂ : (fderiv ℂ T (up y)).det * Complex.exp (-(1 / 2) * form t q n u u) =
        Complex.exp (C₁ + R 0) * (Real.exp (-(energy₀ q y / 2)) : ℂ) * Complex.exp E *
          Complex.exp (-ω) := by
      have h₃ : (fderiv ℂ T (up y)).det * Complex.exp (-(1 / 2) * form t q n u u) =
          (Complex.exp (-(1 / 2) * form t q n u u + ω) * (fderiv ℂ T (up y)).det) *
            Complex.exp (-ω) := by
        have h₄ : Complex.exp (-(1 / 2) * form t q n u u) =
            Complex.exp (-(1 / 2) * form t q n u u + ω) * Complex.exp (-ω) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [h₄]; ring
      rw [h₃, hid]
      congr 1
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hE]; push_cast; ring
    rw [model, ← mul_assoc, h₂]
    ring
  rw [e, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ Real.exp (C₁ + R 0).re * Real.exp (-(energy₀ q y / 2)) *
        (2 * r * (1 + 3 * a) + 3 * a) := by gcongr
    _ = _ := by ring

theorem det_field_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {G' : (ι → ℝ) →L[ℝ] ι → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (h : ‖G'‖ ≤ C) :
    ‖(1 + fieldMatrix G').det‖ ≤ (1 + Fintype.card ι * C) ^ Fintype.card ι := by
  refine (det_le_columns _).trans ?_
  calc ∏ j : ι, ∑ i, ‖(1 + fieldMatrix G') i j‖ ≤ ∏ _j : ι, (1 + Fintype.card ι * C) := by
        refine Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) fun j _ => ?_
        calc _ ≤ ∑ i, (‖(1 : Matrix ι ι ℂ) i j‖ + ‖fieldMatrix G' i j‖) :=
              sum_le_sum fun i _ => by rw [Matrix.add_apply]; exact norm_add_le _ _
          _ = 1 + ∑ i, ‖fieldMatrix G' i j‖ := by
              rw [sum_add_distrib]
              congr 1
              rw [sum_eq_single j (fun i _ hij => by simp [Matrix.one_apply, hij]) (by simp)]
              simp
          _ ≤ 1 + ∑ _i : ι, C := by
              gcongr with i
              refine (norm_le_pi_norm (G' (Pi.single j 1)) i).trans ((G'.le_opNorm _).trans ?_)
              rw [Pi.norm_single, norm_one, mul_one]; exact h
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ = _ := by rw [prod_const, card_univ]

/-- **The exponential of the constant, for a small scale.** -/
theorem exp_asymptotic (h₀ : 0 < p) (h₁ : p < 1) (htq : t < q) (hn : 4 * q ≤ n) {Q k m₀ : ℕ}
    (hQ : 1 ≤ Q) (hk : Q ≤ k) (hm : Q ≤ 5 * m₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
      ‖Complex.exp (logConst t q n k p ((x ^ 8)⁻¹ : ℝ)) * mass₀ t q n -
        ∫ y : Blocks t n → ℝ, model t q n p m₀ ((x ^ 8)⁻¹ : ℝ) (up y)‖ ≤ K * (x ^ Q)⁻¹ := by
  classical
  obtain ⟨κ, hκ, hgap⟩ := energy₀_gap (n := n) htq (by omega)
  obtain ⟨CM, hCM, hmodel⟩ := model_bound h₀.le h₁.le htq hn m₀ hκ hgap
  obtain ⟨KN, hKN, hnormal⟩ := normal_large h₀ h₁ htq hn (show 1 ≤ k by omega)
  obtain ⟨CA, hCA, happrox⟩ := term_approx (t := t) (q := q) (n := n) h₀ h₁ (show 1 ≤ m₀ by omega)
  obtain ⟨CG, hCG, hwindow⟩ := exists_window (Blocks t n)
  set CD : ℝ := (1 + Fintype.card (Blocks t n) * CG) ^ Fintype.card (Blocks t n) with hCD
  have hCD0 : 0 ≤ CD := by positivity
  set A : ℝ := n.choose t * (q.choose t + 2) with hA
  set K₁ : ℝ := Real.exp A * (2 * KN * (1 + 3 * CA) + 3 * CA) + (CD * CM + Real.exp A) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hdom : Integrable fun y : Blocks t n → ℝ => Real.exp (-(κ / 8 * ∑ a, y a ^ 2)) :=
    square_integrable (by positivity)
  refine ⟨K₁ * ∫ y : Blocks t n → ℝ, Real.exp (-(κ / 8 * ∑ a, y a ^ 2)),
    mul_nonneg hK₁0 (integral_nonneg fun _ => (Real.exp_pos _).le), ?_⟩
  have hexp : ∀ᶠ x : ℝ in atTop, x ^ Q * Real.exp (-x) ≤ 1 :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero Q).eventually_le_const one_pos
  filter_upwards [hnormal, happrox, hexp, eventually_ge_atTop 2, eventually_ge_atTop (512 / κ),
    eventually_ge_atTop KN] with x hx₁ hx₂ hx₃ hx2 hxκ hxK
  obtain ⟨T, R, C₁, ε, N, hC, hre, hε, hr⟩ := hx₁
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxQ : 0 < x ^ Q := by positivity
  set z : ℂ := (((x ^ 8)⁻¹ : ℝ) : ℂ) with hz
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
  obtain ⟨G, g₁, g₂, g₃, g₄, g₅⟩ := hwindow x T hx1 N.diff N.close N.columns
  have hdef := plane_deformation (model_differentiable h₀.le h₁.le m₀ z)
    (model_integrable h₀.le h₁.le htq hn m₀ hz1) g₁ g₂ g₃
  set C := logConst t q n k p z with hCdef
  -- the sizes of the errors
  have hkQ : (x ^ k)⁻¹ ≤ (x ^ Q)⁻¹ := inv_anti₀ hxQ (pow_le_pow_right₀ hx1 hk)
  have hmQ : (x ^ 5)⁻¹ ^ m₀ ≤ (x ^ Q)⁻¹ := by
    rw [inv_pow, ← pow_mul]; exact inv_anti₀ hxQ (pow_le_pow_right₀ hx1 hm)
  have hQ1 : (x ^ Q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
  have hr1 : KN * (x ^ k)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc KN ≤ x := hxK
      _ = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ k := pow_le_pow_right₀ hx1 (by omega)
  have hfar : ∀ y : Blocks t n → ℝ, x / 8 ≤ ‖y‖ → Real.exp (-(κ / 4 * ∑ a, y a ^ 2)) ≤
      (x ^ Q)⁻¹ * Real.exp (-(κ / 8 * ∑ a, y a ^ 2)) := by
    intro y hy
    have h₂ := norm_sq_le_sum y
    have h₃ : (x / 8) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
    have h₄ : x ≤ κ / 8 * ∑ a, y a ^ 2 := by
      have h₅ : 512 ≤ x * κ := by rwa [div_le_iff₀ hκ] at hxκ
      have h₆ : κ / 8 * (x / 8) ^ 2 ≤ κ / 8 * ∑ a, y a ^ 2 := by
        have := h₃.trans h₂
        gcongr
      refine le_trans ?_ h₆
      calc x = 512 * x / 512 := by ring
        _ ≤ x * κ * x / 512 := by gcongr
        _ = _ := by ring
    have h₇ : Real.exp (-x) ≤ (x ^ Q)⁻¹ := by
      rw [← one_div, le_div_iff₀ hxQ]; linarith
    calc Real.exp (-(κ / 4 * ∑ a, y a ^ 2)) = Real.exp (-(κ / 8 * ∑ a, y a ^ 2)) *
          Real.exp (-(κ / 8 * ∑ a, y a ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-x) * Real.exp (-(κ / 8 * ∑ a, y a ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      _ ≤ _ := by gcongr
  have hen : ∀ y : Blocks t n → ℝ, Real.exp (-(energy₀ q y / 2)) ≤
      Real.exp (-(κ / 4 * ∑ a, y a ^ 2)) := fun y => by
    have h₂ := hgap y
    have h₃ : 0 ≤ ∑ a, y a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h₄ : 0 ≤ κ * ∑ a, y a ^ 2 := by positivity
    exact Real.exp_le_exp.mpr (by linarith)
  have hmono : ∀ y : Blocks t n → ℝ, Real.exp (-(κ / 4 * ∑ a, y a ^ 2)) ≤
      Real.exp (-(κ / 8 * ∑ a, y a ^ 2)) := fun y => by
    have h₃ : 0 ≤ κ * ∑ a, y a ^ 2 := mul_nonneg hκ.le (sum_nonneg fun _ _ => sq_nonneg _)
    exact Real.exp_le_exp.mpr (by linarith)
  have hCre : Real.exp C.re ≤ Real.exp A := Real.exp_le_exp.mpr hre
  -- the pointwise comparison
  have hpt : ∀ y : Blocks t n → ℝ,
      ‖(1 + fieldMatrix (fderiv ℝ G y)).det * model t q n p m₀ z (up y + G y) -
        Complex.exp C * (Real.exp (-(energy₀ q y / 2)) : ℂ)‖ ≤
        K₁ * (x ^ Q)⁻¹ * Real.exp (-(κ / 8 * ∑ a, y a ^ 2)) := by
    intro y
    rcases lt_or_ge ‖y‖ (x / 8) with hy | hy
    · obtain ⟨e₁, e₂⟩ := g₅ y hy
      have h₂ := near_value (KA := 0) h₀ h₁ N hε hx2 hr hr1 (a := CA * (x ^ 5)⁻¹ ^ m₀) hx₂
        (by positivity) hy
      rw [hC] at h₂
      rw [e₁, e₂, det_excess]
      refine h₂.trans ?_
      have hX := hCA
      have h₃ : 2 * (KN * (x ^ k)⁻¹) * (1 + 3 * (CA * (x ^ 5)⁻¹ ^ m₀)) + 3 * (CA * (x ^ 5)⁻¹ ^ m₀) ≤
          (2 * KN * (1 + 3 * CA) + 3 * CA) * (x ^ Q)⁻¹ := by
        have h₄ : (x ^ 5)⁻¹ ^ m₀ ≤ 1 := hmQ.trans hQ1
        calc _ ≤ 2 * (KN * (x ^ Q)⁻¹) * (1 + 3 * (CA * 1)) + 3 * (CA * (x ^ Q)⁻¹) := by gcongr
          _ = _ := by ring
      calc _ ≤ Real.exp A * ((2 * KN * (1 + 3 * CA) + 3 * CA) * (x ^ Q)⁻¹) *
            Real.exp (-(κ / 8 * ∑ a, y a ^ 2)) := by
              have h₆ := (hen y).trans (hmono y)
              have h₇ := (Real.exp_pos (-(energy₀ q y / 2))).le
              exact mul_le_mul (mul_le_mul hCre h₃ (by positivity) (Real.exp_pos _).le) h₆ h₇
                (by positivity)
        _ = Real.exp A * (2 * KN * (1 + 3 * CA) + 3 * CA) * (x ^ Q)⁻¹ *
            Real.exp (-(κ / 8 * ∑ a, y a ^ 2)) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (Real.exp_pos _).le
            rw [hK₁]
            have : 0 ≤ CD * CM + Real.exp A := by positivity
            linarith
    · have h₂ := hmodel y (G y) z (g₄ y) hz1
      have h₃ := det_field_bound hCG (g₂ y)
      have h₄ := hfar y hy
      have h₅ := hen y
      calc _ ≤ ‖(1 + fieldMatrix (fderiv ℝ G y)).det * model t q n p m₀ z (up y + G y)‖ +
            ‖Complex.exp C * (Real.exp (-(energy₀ q y / 2)) : ℂ)‖ := norm_sub_le _ _
        _ ≤ CD * (CM * Real.exp (-(κ / 4 * ∑ a, y a ^ 2))) +
            Real.exp A * Real.exp (-(κ / 4 * ∑ a, y a ^ 2)) := by
            rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            exact add_le_add (mul_le_mul h₃ h₂ (norm_nonneg _) hCD0)
              (mul_le_mul hCre h₅ (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = (CD * CM + Real.exp A) * Real.exp (-(κ / 4 * ∑ a, y a ^ 2)) := by ring
        _ ≤ (CD * CM + Real.exp A) * ((x ^ Q)⁻¹ * Real.exp (-(κ / 8 * ∑ a, y a ^ 2))) := by gcongr
        _ = (CD * CM + Real.exp A) * (x ^ Q)⁻¹ * Real.exp (-(κ / 8 * ∑ a, y a ^ 2)) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (Real.exp_pos _).le
            rw [hK₁]
            have : 0 ≤ Real.exp A * (2 * KN * (1 + 3 * CA) + 3 * CA) := by positivity
            linarith
  have hgauss : Integrable fun y : Blocks t n → ℝ => Real.exp (-(energy₀ q y / 2)) :=
    (square_integrable (show 0 < κ / 4 by positivity)).mono'
      (Real.continuous_exp.comp ((energy₀_continuous.div_const 2).neg)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hen y)
  have hcont : Continuous fun y : Blocks t n → ℝ =>
      (1 + fieldMatrix (fderiv ℝ G y)).det * model t q n p m₀ z (up y + G y) := by
    have hG' := g₁.continuous_fderiv one_ne_zero
    refine Continuous.mul (Continuous.matrix_det (continuous_const.add ?_)) ?_
    · refine continuous_matrix fun i j => ?_
      exact (continuous_apply i).comp (hG'.clm_apply continuous_const)
    · exact (model_differentiable h₀.le h₁.le m₀ z).continuous.comp
        (up_continuous.add g₁.continuous)
  have hdiff : Integrable fun y : Blocks t n → ℝ =>
      (1 + fieldMatrix (fderiv ℝ G y)).det * model t q n p m₀ z (up y + G y) -
        Complex.exp C * (Real.exp (-(energy₀ q y / 2)) : ℂ) := by
    refine (hdom.const_mul (K₁ * (x ^ Q)⁻¹)).mono' ?_ (Eventually.of_forall hpt)
    exact (hcont.aestronglyMeasurable).sub ((hgauss.ofReal.const_mul _).aestronglyMeasurable)
  have hJ : Integrable fun y : Blocks t n → ℝ =>
      (1 + fieldMatrix (fderiv ℝ G y)).det * model t q n p m₀ z (up y + G y) := by
    refine (hdiff.add (hgauss.ofReal.const_mul (Complex.exp C))).congr
      (Eventually.of_forall fun y => ?_)
    simp
  have hfin : (∫ y : Blocks t n → ℝ, model t q n p m₀ z (up y)) - Complex.exp C * mass₀ t q n =
      ∫ y : Blocks t n → ℝ, ((1 + fieldMatrix (fderiv ℝ G y)).det *
        model t q n p m₀ z (up y + G y) -
        Complex.exp C * (Real.exp (-(energy₀ q y / 2)) : ℂ)) := by
    have h₂ := integral_sub hJ (hgauss.ofReal.const_mul (Complex.exp C))
    rw [hdef, integral_const_mul] at h₂
    have h₃ : ∫ y : Blocks t n → ℝ, ((Real.exp (-(energy₀ q y / 2)) : ℝ) : ℂ) =
        ((mass₀ t q n : ℝ) : ℂ) := integral_complex_ofReal
    rw [← h₃]
    exact h₂.symm
  rw [norm_sub_rev, hfin]
  refine (norm_integral_le_of_norm_le (hdom.const_mul _) (Eventually.of_forall hpt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul]; ring

end

end DesignCount
