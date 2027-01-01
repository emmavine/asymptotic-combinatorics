module

public import DesignCount.Window
public import DesignCount.Polynomials
public import DesignCount.Integral

@[expose] public section

/-!
# The constant for a small scale

For a fixed number of points the exponential of the constant at the scale `z = x^(-8)` is, up to an
error `O(x^(-Q))`, the sum of the Gaussian moments of the coefficients `term` times the powers of
`z` (`exp_asymptotic`). The change of variables of the normal form is cut off and applied to an
entire function, a polynomial times a Gaussian function.
-/

namespace DesignCount

open Metric Set Filter Topology Finset MeasureTheory

noncomputable section

/-! ## Elementary bounds -/

theorem poly_exp_bound (D : ℕ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → (2 + s) ^ D * Real.exp (A * (s + 1)) ≤ C * Real.exp (c * s ^ 2) := by
  refine ⟨D.factorial * Real.exp (2 + A + (A + 1) ^ 2 / (4 * c)), by positivity, fun s hs => ?_⟩
  have h₁ := Real.pow_div_factorial_le_exp (2 + s) (by linarith) D
  rw [div_le_iff₀ (by positivity)] at h₁
  have h₂ : (A + 1) * s ≤ c * s ^ 2 + (A + 1) ^ 2 / (4 * c) := by
    have : c * s ^ 2 + (A + 1) ^ 2 / (4 * c) - (A + 1) * s =
        (2 * c * s - (A + 1)) ^ 2 / (4 * c) := by field_simp; ring
    have h₃ : 0 ≤ (2 * c * s - (A + 1)) ^ 2 / (4 * c) := by positivity
    linarith
  calc _ ≤ Real.exp (2 + s) * D.factorial * Real.exp (A * (s + 1)) := by gcongr
    _ = D.factorial * Real.exp (2 + s + A * (s + 1)) := by rw [Real.exp_add (2 + s)]; ring
    _ ≤ D.factorial * Real.exp (2 + A + (A + 1) ^ 2 / (4 * c) + c * s ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith
    _ = _ := by rw [Real.exp_add _ (c * s ^ 2)]; ring

theorem norm_sq_le_sum {ι : Type*} [Fintype ι] (y : ι → ℝ) : ‖y‖ ^ 2 ≤ ∑ a, y a ^ 2 := by
  have h₀ : 0 ≤ ∑ a, y a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖y‖ ≤ Real.sqrt (∑ a, y a ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a => ?_
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact single_le_sum (f := fun a => y a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (∑ a, y a ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt h₀

theorem square_integrable {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 < c) :
    Integrable fun y : ι → ℝ => Real.exp (-(c * ∑ a, y a ^ 2)) := by
  have hP : ((2 * c) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  refine (gauss_integrable hP).congr (Eventually.of_forall fun y => ?_)
  have : quad ((2 * c) • (1 : Matrix ι ι ℝ)) y = 2 * c * ∑ a, y a ^ 2 := by
    rw [quad, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, sq]
  beta_reduce
  rw [this]; congr 1; ring

variable {t q n k : ℕ} {p : ℝ}

/-- The real quadratic form. -/
def energy₀ (q : ℕ) (y : Blocks t n → ℝ) : ℝ :=
  (topIndex t q n : ℝ)⁻¹ * ∑ B : Blocks q n, realSum y B ^ 2

theorem form_up (y : Blocks t n → ℝ) : form t q n (up y) (up y) = (energy₀ q y : ℂ) := by
  have h := form_real (q := q) y 1
  simp only [one_mul, one_pow] at h
  exact h

theorem energy₀_gap (htq : t < q) (hn : 2 * q ≤ n) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y : Blocks t n → ℝ, κ * ∑ a, y a ^ 2 ≤ energy₀ q y := by
  obtain ⟨K, hK, H⟩ := gram_gap htq
  have hK0 : 0 < K := by linarith
  refine ⟨K⁻¹, by positivity, fun y => ?_⟩
  have h := H n hn (1 / 2) (by norm_num) y
  have hd : (0 : ℝ) < topIndex t q n := by exact_mod_cast topIndex_pos htq (by omega)
  rw [quad_gram] at h
  rw [energy₀, le_inv_mul_iff₀ hd]
  have e : (1 / 2 : ℝ) * (1 - 1 / 2) * topIndex t q n / K * ∑ a, y a ^ 2 =
      1 / 4 * (topIndex t q n * (K⁻¹ * ∑ a, y a ^ 2)) := by field_simp; ring
  rw [e] at h
  linarith

/-- The function which is integrated. -/
def model (t q n : ℕ) (p : ℝ) (m₀ : ℕ) (z : ℂ) (u : Blocks t n → ℂ) : ℂ :=
  Complex.exp (-(1 / 2) * form t q n u u) * ∑ m ∈ Finset.range m₀, term t q n p m u * z ^ m

theorem model_differentiable (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (m₀ : ℕ) (z : ℂ) :
    Differentiable ℂ (model t q n p m₀ z) := by
  have hf : Differentiable ℂ fun u : Blocks t n → ℂ => form t q n u u :=
    (form t q n).differentiable.clm_apply differentiable_id
  exact ((hf.const_mul _).cexp).mul (Differentiable.fun_sum fun m _ =>
    (term_regular h₀ h₁ m).1.mul_const _)

theorem sum_growth (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (m₀ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ,
    ∀ (u : Blocks t n → ℂ) (z : ℂ), ‖z‖ ≤ 1 →
      ‖∑ m ∈ Finset.range m₀, term t q n p m u * z ^ m‖ ≤ C * (1 + ‖u‖) ^ D := by
  choose C hC D hD using fun m => (term_regular (t := t) (q := q) (n := n) h₀ h₁ m).2
  refine ⟨∑ m ∈ Finset.range m₀, C m, sum_nonneg fun m _ => hC m,
    ∑ m ∈ Finset.range m₀, D m, fun u z hz => ?_⟩
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  have h1 : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg u)
  have h₂ : D m ≤ ∑ m ∈ Finset.range m₀, D m := single_le_sum (fun _ _ => Nat.zero_le _) hm
  rw [norm_mul, norm_pow]
  calc ‖term t q n p m u‖ * ‖z‖ ^ m ≤ C m * (1 + ‖u‖) ^ D m * 1 := by
        gcongr
        · exact mul_nonneg (hC m) (by positivity)
        · exact hD m u
        · exact pow_le_one₀ (norm_nonneg _) hz
    _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 h₂) (hC m)

/-- The model function near the real space. -/
theorem model_bound (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (htq : t < q) (hn : 4 * q ≤ n) (m₀ : ℕ) {κ : ℝ}
    (hκ : 0 < κ) (hgap : ∀ y : Blocks t n → ℝ, κ * ∑ a, y a ^ 2 ≤ energy₀ q y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Blocks t n → ℝ) (g : Blocks t n → ℂ) (z : ℂ), ‖g‖ ≤ 1 → ‖z‖ ≤ 1 →
      ‖model t q n p m₀ z (up y + g)‖ ≤ C * Real.exp (-(κ / 4 * ∑ a, y a ^ 2)) := by
  obtain ⟨C₁, hC₁, D, hD⟩ := sum_growth (t := t) (q := q) (n := n) h₀ h₁ m₀
  set b : ℝ := (q.choose t : ℝ) with hb
  set A : ℝ := b * n.choose t with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨C₂, hC₂, hE⟩ := poly_exp_bound D hA0 (show 0 < κ / 4 by positivity)
  have hF := frame_designs (n := n) htq hn
  refine ⟨C₁ * C₂, by positivity, fun y g z hg hz => ?_⟩
  have hsumg : ∑ a, ‖g a‖ ≤ n.choose t := by
    calc ∑ a, ‖g a‖ ≤ ∑ _a : Blocks t n, (1 : ℝ) := sum_le_sum fun a _ => (norm_le_pi_norm g a).trans hg
      _ = _ := by rw [sum_const, card_univ, card_blocks, nsmul_eq_mul, mul_one]
  have s₁ : ‖form t q n g (up y)‖ ≤ A * ‖y‖ := by
    refine (hF.size g (up y)).trans ?_
    rw [up_norm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left hsumg (Nat.cast_nonneg _)
  have s₂ : ‖form t q n g g‖ ≤ A := by
    refine (hF.size g g).trans ?_
    calc _ ≤ b * n.choose t * 1 := by gcongr
      _ = _ := mul_one _
  have e₁ : -(1 / 2) * form t q n (up y + g) (up y + g) =
      ((-(energy₀ q y / 2) : ℝ) : ℂ) + (-form t q n g (up y) - 1 / 2 * form t q n g g) := by
    simp only [map_add, ContinuousLinearMap.add_apply, form_up, hF.symm (up y) g]
    push_cast; ring
  have s₃ : ‖Complex.exp (-(1 / 2) * form t q n (up y + g) (up y + g))‖ ≤
      Real.exp (-(energy₀ q y / 2) + A * (‖y‖ + 1)) := by
    rw [e₁, Complex.norm_exp, Complex.add_re, Complex.ofReal_re]
    refine Real.exp_le_exp.mpr (add_le_add_right ?_ _)
    refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_neg, norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    linarith
  have s₄ : ‖∑ m ∈ Finset.range m₀, term t q n p m (up y + g) * z ^ m‖ ≤ C₁ * (2 + ‖y‖) ^ D := by
    refine (hD _ z hz).trans ?_
    have : ‖up y + g‖ ≤ ‖y‖ + 1 := (norm_add_le _ _).trans (by rw [up_norm]; gcongr)
    have h₃ : 1 + ‖up y + g‖ ≤ 2 + ‖y‖ := by linarith
    gcongr
  rw [model, norm_mul]
  have s₅ := hE ‖y‖ (norm_nonneg _)
  have s₆ := norm_sq_le_sum y
  have s₇ := hgap y
  calc _ ≤ Real.exp (-(energy₀ q y / 2) + A * (‖y‖ + 1)) * (C₁ * (2 + ‖y‖) ^ D) :=
        mul_le_mul s₃ s₄ (norm_nonneg _) (Real.exp_pos _).le
    _ = C₁ * Real.exp (-(energy₀ q y / 2)) * ((2 + ‖y‖) ^ D * Real.exp (A * (‖y‖ + 1))) := by
        rw [Real.exp_add]; ring
    _ ≤ C₁ * Real.exp (-(energy₀ q y / 2)) * (C₂ * Real.exp (κ / 4 * ‖y‖ ^ 2)) := by gcongr
    _ = C₁ * C₂ * Real.exp (-(energy₀ q y / 2) + κ / 4 * ‖y‖ ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith

theorem model_integrable (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (htq : t < q) (hn : 4 * q ≤ n) (m₀ : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : Integrable fun y : Blocks t n → ℝ => model t q n p m₀ z (up y) := by
  obtain ⟨κ, hκ, hgap⟩ := energy₀_gap (n := n) htq (by omega)
  obtain ⟨C, hC, H⟩ := model_bound h₀ h₁ htq hn m₀ hκ hgap
  refine ((square_integrable (show 0 < κ / 4 by positivity)).const_mul C).mono'
    (((model_differentiable h₀ h₁ m₀ z).continuous.comp up_continuous).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  have := H y 0 z (by simp) hz
  rwa [add_zero] at this

/-! ## The normal form at a small scale -/

/-- All sizes for `z = x^(-8)` and large `x`. -/
theorem normal_large (h₀ : 0 < p) (h₁ : p < 1) (htq : t < q) (hn : 4 * q ≤ n) (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
      ∃ (T : (Blocks t n → ℂ) → Blocks t n → ℂ) (R : (Blocks t n → ℂ) → ℂ) (C₁ : ℂ) (ε : ℝ),
        Normal (form t q n) (remainder t q n p ((x ^ 8)⁻¹ : ℝ)) x (x / 2) ε 1 1 T C₁ R ∧
        C₁ + R 0 = logConst t q n k p ((x ^ 8)⁻¹ : ℝ) ∧
        (logConst t q n k p ((x ^ 8)⁻¹ : ℝ)).re ≤ n.choose t * (q.choose t + 2) ∧
        0 ≤ ε ∧ ε * (n.choose t * (x / 2)) ≤ K * (x ^ k)⁻¹ := by
  refine ⟨rateConst t q k ^ k * (4 * (q.choose t : ℝ) ^ 2 * n.choose t), by
    have := rateConst_nonneg t q k; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (16 * k * (inverseConst t q t * (4 * (q.choose t : ℝ) ^ 2)) + 1),
    eventually_ge_atTop (rateConst t q k),
    eventually_ge_atTop
      (2 * (1 + 0) * (64 * (k : ℝ) ^ 2 * inverseConst t q t * (q.choose t : ℝ) ^ 2) + 1),
    eventually_ge_atTop (4 * (q.choose t : ℝ) + 4 * period' t q + 2),
    eventually_ge_atTop (4 * (q.choose t : ℝ) ^ 2), eventually_ge_atTop 1,
    eventually_ge_atTop (spreadBound t q)] with x f₁ f₂ f₃ f₄ f₅ hx1 f₆
  have hx0 : 0 < x := by linarith
  have hx8 : 0 < x ^ 8 := by positivity
  set Z := 2 / x ^ 8 with hZ
  have hZ0 : 0 < Z := by positivity
  have hZx : Z * x ^ 8 ≤ 2 := by rw [hZ, div_mul_cancel₀ _ hx8.ne']
  obtain ⟨s₁, s₂, s₃, s₄, -, -, s₇⟩ :=
    sizes_of_large htq hZ0 hx1 hZx hk le_rfl f₁ f₂ f₃ f₄ f₆
  have hsz' := sizeR_le (t := t) (q := q) hZ0 hx1 hZx
  have hsz : sizeR t q Z x ≤ 1 := hsz'.trans (by rw [div_le_one hx0]; exact f₅)
  have hs0 : 0 ≤ sizeR t q Z x := by unfold sizeR; positivity
  obtain ⟨-, hre⟩ := logConst_disc h₀ h₁ htq hn hk hZ0 hx0 s₁ s₂ s₃ (by linarith) s₇ hsz
  set z : ℂ := (((x ^ 8)⁻¹ : ℝ) : ℂ) with hz
  have hzn : ‖z‖ = (x ^ 8)⁻¹ := by
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hzZ : ‖z‖ < Z := by
    rw [hzn, hZ, div_eq_mul_inv]; linarith [inv_pos.mpr hx8]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsm : Small (remainder t q n p z) x (sizeR t q Z x) := by
    refine (remainder_small h₀ h₁ htq.le (topIndex_pos htq (by omega)) (z := z) (ρ := x)
      (le_trans (by gcongr) s₁)).mono ?_
    unfold sizeR; gcongr
  have N := normal_iterate (frame_designs htq hn) hsm hs0 (show 0 < x / (4 * k) by positivity) s₂
    (spreadBound_nonneg t q) s₃ k
  have e : x - 2 * k * (x / (4 * k)) = x / 2 := by field_simp; ring
  rw [e] at N
  have hrate0 : 0 ≤ rate t q k Z x := by
    have := inverseConst_nonneg t q t
    have := spreadBound_nonneg t q
    unfold rate gain; positivity
  have htilt : tilt t q k Z x ≤ 1 := by linarith
  refine ⟨_, _, _, rate t q k Z x ^ k * sizeR t q Z x,
    { small := N.small, maps := N.maps, diff := N.diff
      close := fun u hu => (N.close u hu).trans s₇
      columns := fun u hu a => (N.columns u hu a).trans htilt
      identity := N.identity }, rfl, hre z (mem_ball_zero_iff.mpr hzZ), by positivity, ?_⟩
  have hrate := rate_small hZ0 hx1 hZx hk f₆
  calc rate t q k Z x ^ k * sizeR t q Z x * (n.choose t * (x / 2))
      ≤ (rateConst t q k / x) ^ k * (4 * (q.choose t : ℝ) ^ 2 / x) * (n.choose t * (x / 1)) := by
        have := rateConst_nonneg t q k
        gcongr
        norm_num
    _ = _ := by rw [div_pow]; field_simp

end

end DesignCount
