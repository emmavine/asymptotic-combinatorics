module

public import Mathlib

/-!
# Lot F, first part: a central limit theorem from the small subfamilies

`eventually_norm_charFun_sub_le`: if every subfamily of at most `k` of the variables `Y p`, `p ∈ ι`, is asymptotically
Gaussian with independent coordinates, then the characteristic function of the whole sum is close to that of the Gaussian,
with an error `4 * 2^(-k) * exp (2 u² V)` which does not depend on the number of variables (`V` is the total variance).

The variables are truncated with `x ↦ L sin (x / L)`, a trigonometric polynomial: its joint moments are combinations of
joint characteristic functions.  No subsequence, no determination by moments.
-/

@[expose] public section


namespace Schedules.Limit

open Finset MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal

/-! ## Elementary inequalities -/

theorem taylor_nonneg {c : ℂ} (hc : ‖c‖ = 1) (hre : c.re = 0) (k : ℕ) : ∀ x : ℝ, 0 ≤ x →
    ‖exp (c * x) - ∑ j ∈ range k, (c * x) ^ j / (j.factorial : ℂ)‖ ≤ x ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero =>
    intro x _
    have : ‖exp (c * x)‖ = 1 := by rw [Complex.norm_exp]; simp [hre]
    simp [this]
  | succ k ih =>
    intro x hx
    have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => exp (c * y) - ∑ j ∈ range (k + 1), (c * y) ^ j / (j.factorial : ℂ))
        (c * (exp (c * y) - ∑ j ∈ range k, (c * y) ^ j / (j.factorial : ℂ))) y := by
      intro y
      have h0 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
      have h1 : HasDerivAt (fun y : ℝ => exp (c * y)) (exp (c * y) * c) y := h0.cexp
      have h2 : HasDerivAt (fun y : ℝ => ∑ j ∈ range (k + 1), (c * y) ^ j / (j.factorial : ℂ))
          (∑ j ∈ range (k + 1), ((j : ℂ) * (c * y) ^ (j - 1) * c) / (j.factorial : ℂ)) y :=
        HasDerivAt.fun_sum fun j _ => (h0.pow j).div_const _
      convert h1.sub h2 using 1
      rw [sum_range_succ', mul_sub, mul_comm c]
      congr 1
      rw [mul_sum]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      have : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have : ((j.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      push_cast
      field_simp
    have hB : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ (k + 1) / ((k + 1).factorial : ℝ)) (y ^ k / (k.factorial : ℝ)) y := by
      intro y
      convert (hasDerivAt_pow (k + 1) y).div_const ((k + 1).factorial : ℝ) using 1
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      have : ((k : ℝ) + 1) ≠ 0 := by positivity
      have : ((k.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      push_cast
      field_simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
      (f := fun y : ℝ => exp (c * y) - ∑ j ∈ range (k + 1), (c * y) ^ j / (j.factorial : ℂ))
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt) ?_ hB (fun y hy => ?_)
      ⟨hx, le_rfl⟩
    · simp [sum_range_succ']
    · rw [norm_mul, hc, one_mul]; exact ih y hy.1

/-- Taylor formula for `exp (i x)` with an integral-type remainder. -/
theorem norm_taylor_le (x : ℝ) (k : ℕ) :
    ‖exp (I * x) - ∑ j ∈ range k, (I * x) ^ j / (j.factorial : ℂ)‖ ≤ |x| ^ k / (k.factorial : ℝ) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact taylor_nonneg (by simp) (by simp) k x h
  · have := taylor_nonneg (c := -I) (by simp) (by simp) k (-x) (by linarith)
    rw [abs_of_nonpos h]
    simpa using this

theorem abs_sub_sin_le_sq (x : ℝ) : |x - Real.sin x| ≤ 2 * x ^ 2 := by
  rcases le_total |x| 1 with h | h
  · refine (Real.abs_sub_sin_le x).trans ?_
    have h1 : |x| ^ 3 ≤ |x| ^ 2 := pow_le_pow_of_le_one (abs_nonneg x) h (by norm_num)
    rw [sq_abs] at h1
    have := sq_nonneg x
    linarith
  · have h1 := abs_sub x (Real.sin x)
    have h2 := Real.abs_sin_le_one x
    have h3 : |x| ≤ |x| ^ 2 := le_self_pow₀ h (by norm_num)
    rw [sq_abs] at h3
    linarith

/-- The smooth truncation. -/
noncomputable def psi (L x : ℝ) : ℝ := L * Real.sin (x / L)

theorem continuous_psi (L : ℝ) : Continuous (psi L) := by unfold psi; fun_prop

theorem abs_psi_le {L : ℝ} (hL : 0 < L) (x : ℝ) : |psi L x| ≤ |x| := by
  unfold psi
  rw [abs_mul, abs_of_pos hL]
  calc L * |Real.sin (x / L)| ≤ L * |x / L| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hL.le
    _ = |x| := by rw [abs_div, abs_of_pos hL]; field_simp

theorem abs_psi_le' {L : ℝ} (hL : 0 < L) (x : ℝ) : |psi L x| ≤ L := by
  unfold psi
  rw [abs_mul, abs_of_pos hL]
  exact mul_le_of_le_one_right hL.le (Real.abs_sin_le_one _)

theorem abs_sub_psi_le {L : ℝ} (hL : 0 < L) (x : ℝ) : |x - psi L x| ≤ 2 * x ^ 2 / L := by
  have h := abs_sub_sin_le_sq (x / L)
  have e : x - psi L x = L * (x / L - Real.sin (x / L)) := by unfold psi; field_simp
  rw [e, abs_mul, abs_of_pos hL]
  calc _ ≤ L * (2 * (x / L) ^ 2) := by gcongr
    _ = _ := by field_simp

/-- What is lost by the truncation in a characteristic function. -/
noncomputable def cut (u L x : ℝ) : ℝ := min 2 (|u| * |x - psi L x|)

theorem cut_nonneg (u L x : ℝ) : 0 ≤ cut u L x := le_min (by norm_num) (by positivity)

theorem continuous_cut (u L : ℝ) : Continuous (cut u L) := by
  have := continuous_psi L
  unfold cut; fun_prop

theorem norm_exp_sub_exp_le (a b : ℝ) : ‖exp (I * a) - exp (I * b)‖ ≤ min 2 |a - b| := by
  refine le_min ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_I_mul_ofReal, norm_exp_I_mul_ofReal]; norm_num
  · have e : exp (I * a) - exp (I * b) = exp (I * b) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2; push_cast; ring
    rw [e, norm_mul, norm_exp_I_mul_ofReal, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem min_two_sum_le {ι : Type*} (s : Finset ι) (d : ι → ℝ) (hd : ∀ p, 0 ≤ d p) :
    min 2 (∑ p ∈ s, d p) ≤ ∑ p ∈ s, min 2 (d p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [sum_insert hp, sum_insert hp]
    have h1 : 0 ≤ ∑ p ∈ s, min 2 (d p) := sum_nonneg fun p _ => le_min (by norm_num) (hd p)
    rcases le_total 2 (d p) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]
      rcases le_total 2 (∑ p ∈ s, d p) with h2 | h2
      · rw [min_eq_left h2] at ih
        exact (min_le_left _ _).trans (by linarith [hd p])
      · rw [min_eq_right h2] at ih
        exact (min_le_right _ _).trans (by linarith)

/-! ## The truncated sum as a trigonometric polynomial -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Frequencies of the product `∏ i, psi L (y (q i))`. -/
noncomputable def freq (L : ℝ) {j : ℕ} (q : Fin j → ι) (t : Finset (Fin j)) (p : ι) : ℝ :=
  ∑ i, if q i = p then (if i ∈ t then 1 / L else -(1 / L)) else 0

theorem freq_eq_zero {L : ℝ} {j : ℕ} {q : Fin j → ι} (t : Finset (Fin j)) {p : ι} (hp : p ∉ univ.image q) :
    freq L q t p = 0 :=
  sum_eq_zero fun i _ => if_neg fun e => hp (mem_image.2 ⟨i, mem_univ i, e⟩)

theorem prod_psi (L : ℝ) {j : ℕ} (q : Fin j → ι) (y : ι → ℝ) :
    ((∏ i, psi L (y (q i)) : ℝ) : ℂ) = ∑ t ∈ (univ : Finset (Fin j)).powerset,
      ((L / (2 * I)) ^ j * ∏ _i ∈ univ \ t, (-1 : ℂ)) * exp (I * (∑ p, freq L q t p * y p : ℝ)) := by
  have e1 : ∀ x : ℝ, ((psi L x : ℝ) : ℂ) = L / (2 * I) * (exp (I * (1 / L * x : ℝ)) + -exp (I * (-(1 / L) * x : ℝ))) := by
    intro x
    unfold psi
    push_cast
    rw [Complex.sin]
    have : I ≠ 0 := I_ne_zero
    have e2 : -((x : ℂ) / L) * I = I * (-(1 / L) * x) := by ring
    have e3 : (x : ℂ) / L * I = I * (1 / L * x) := by ring
    rw [e2, e3]
    field_simp
    rw [I_sq]; ring
  rw [Complex.ofReal_prod]
  simp only [e1]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_add, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have e4 : ∑ p, freq L q t p * y p = ∑ i, (if i ∈ t then 1 / L else -(1 / L)) * y (q i) := by
    simp only [freq, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [ite_mul]
  have e5 : ∀ i, -exp (I * (-(1 / L) * y (q i) : ℝ)) = (-1) * exp (I * (-(1 / L) * y (q i) : ℝ)) := fun i => by ring
  rw [e4, mul_assoc]
  congr 1
  simp only [e5]
  rw [prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [← mul_sum, ← mul_sum, ← mul_add]
  congr 1
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_add]
  congr 1
  rw [← sum_sdiff (subset_univ t), add_comm]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [if_neg (mem_sdiff.1 hi).2]
  · exact sum_congr rfl fun i hi => by rw [if_pos hi]

section Integrals
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ}

theorem integrable_of_bound {E : Type*} [NormedAddCommGroup E] {f : Ω → E} (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (h : ∀ ω, ‖f ω‖ ≤ C) : Integrable f μ := Integrable.of_bound hf C (Eventually.of_forall h)

theorem integrable_exp_I {f : Ω → ℝ} (hf : Measurable f) : Integrable (fun ω => exp (I * (f ω : ℝ))) μ :=
  integrable_of_bound (by fun_prop) 1 fun ω => (norm_exp_I_mul_ofReal _).le

/-- Joint moments of the truncated variables are combinations of joint characteristic functions. -/
theorem integral_prod_psi (hY : ∀ p, Measurable (Y p)) (L : ℝ) {j : ℕ} (q : Fin j → ι) :
    ((∫ ω, ∏ i, psi L (Y (q i) ω) ∂μ : ℝ) : ℂ) = ∑ t ∈ (univ : Finset (Fin j)).powerset,
      ((L / (2 * I)) ^ j * ∏ _i ∈ univ \ t, (-1 : ℂ)) * ∫ ω, exp (I * (∑ p, freq L q t p * Y p ω : ℝ)) ∂μ := by
  rw [← integral_complex_ofReal]
  have e : ∀ ω, ((∏ i, psi L (Y (q i) ω) : ℝ) : ℂ) = _ := fun ω => prod_psi L q fun p => Y p ω
  simp only [e]
  rw [integral_finsetSum _ fun t _ => (integrable_exp_I (by fun_prop)).const_mul _]
  exact sum_congr rfl fun t _ => integral_const_mul _ _

/-- The truncated sum. -/
noncomputable def trunc (Y : ι → Ω → ℝ) (L : ℝ) (ω : Ω) : ℝ := ∑ p, psi L (Y p ω)

theorem measurable_trunc (hY : ∀ p, Measurable (Y p)) (L : ℝ) : Measurable (trunc Y L) :=
  Finset.measurable_sum _ fun p _ => (continuous_psi L).measurable.comp (hY p)

theorem abs_trunc_le {L : ℝ} (hL : 0 < L) (ω : Ω) : |trunc Y L ω| ≤ Fintype.card ι * L := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => abs_psi_le' hL _).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem integrable_trunc_pow (hY : ∀ p, Measurable (Y p)) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Integrable (fun ω => trunc Y L ω ^ j) μ :=
  integrable_of_bound ((measurable_trunc hY L).pow_const j).aestronglyMeasurable ((Fintype.card ι * L) ^ j) fun ω => by
    rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_trunc_le hL ω) j

theorem integral_trunc_pow (hY : ∀ p, Measurable (Y p)) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    ∫ ω, trunc Y L ω ^ j ∂μ = ∑ q : Fin j → ι, ∫ ω, ∏ i, psi L (Y (q i) ω) ∂μ := by
  have hi : ∀ q : Fin j → ι, Integrable (fun ω => ∏ i, psi L (Y (q i) ω)) μ := by
    intro q
    refine integrable_of_bound ?_ (L ^ j) fun ω => ?_
    · exact (Finset.measurable_prod _ fun i _ => (continuous_psi L).measurable.comp (hY (q i))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_prod]
      calc _ ≤ ∏ _i : Fin j, L := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => abs_psi_le' hL _
        _ = L ^ j := by simp
  simp only [trunc, Fintype.sum_pow]
  exact integral_finsetSum _ fun q _ => hi q

/-- Truncation inside a characteristic function. -/
theorem norm_charFun_trunc_le (hY : ∀ p, Measurable (Y p)) (u L : ℝ) :
    ‖(∫ ω, exp (I * (u * ∑ p, Y p ω : ℝ)) ∂μ) - ∫ ω, exp (I * (u * trunc Y L ω : ℝ)) ∂μ‖ ≤
      ∑ p, ∫ ω, cut u L (Y p ω) ∂μ := by
  have hm := measurable_trunc hY L
  have hi : ∀ p, Integrable (fun ω => cut u L (Y p ω)) μ := fun p =>
    integrable_of_bound ((continuous_cut u L).measurable.comp (hY p)).aestronglyMeasurable 2 fun ω => by
      rw [Real.norm_of_nonneg (cut_nonneg _ _ _)]; exact min_le_left _ _
  rw [← integral_sub (integrable_exp_I (by fun_prop)) (integrable_exp_I (by fun_prop)), ← integral_finsetSum _ fun p _ => hi p]
  refine norm_integral_le_of_norm_le (integrable_finsetSum _ fun p _ => hi p) (Eventually.of_forall fun ω => ?_)
  refine (norm_exp_sub_exp_le _ _).trans (le_trans ?_ (min_two_sum_le univ _ fun p => by positivity))
  refine min_le_min_left _ ?_
  rw [← mul_sub, abs_mul, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [trunc, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- Taylor expansion of the characteristic function of the truncated sum. -/
theorem norm_charFun_taylor_le (hY : ∀ p, Measurable (Y p)) {L : ℝ} (hL : 0 < L) (u : ℝ) {k : ℕ} (hk : Even k) :
    ‖(∫ ω, exp (I * (u * trunc Y L ω : ℝ)) ∂μ) -
        ∑ j ∈ range k, (I * u) ^ j / (j.factorial : ℂ) * ((∫ ω, trunc Y L ω ^ j ∂μ : ℝ) : ℂ)‖ ≤
      |u| ^ k / (k.factorial : ℝ) * ∫ ω, trunc Y L ω ^ k ∂μ := by
  have hm := measurable_trunc hY L
  have e1 : ∀ j, (I * u) ^ j / (j.factorial : ℂ) * ((∫ ω, trunc Y L ω ^ j ∂μ : ℝ) : ℂ) =
      ∫ ω, (I * u) ^ j / (j.factorial : ℂ) * ((trunc Y L ω ^ j : ℝ) : ℂ) ∂μ := by
    intro j; rw [integral_const_mul, integral_complex_ofReal]
  have hi : ∀ j, Integrable (fun ω => (I * u) ^ j / (j.factorial : ℂ) * ((trunc Y L ω ^ j : ℝ) : ℂ)) μ := fun j =>
    (integrable_trunc_pow hY hL j).ofReal.const_mul _
  simp only [e1]
  rw [← integral_finsetSum _ fun j _ => hi j, ← integral_sub (integrable_exp_I (by fun_prop))
    (integrable_finsetSum _ fun j _ => hi j), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_trunc_pow hY hL k).const_mul _) (Eventually.of_forall fun ω => ?_)
  have h := norm_taylor_le (u * trunc Y L ω) k
  have e2 : ∑ j ∈ range k, (I * u) ^ j / (j.factorial : ℂ) * ((trunc Y L ω ^ j : ℝ) : ℂ) =
      ∑ j ∈ range k, (I * ((u * trunc Y L ω : ℝ) : ℂ)) ^ j / (j.factorial : ℂ) :=
    sum_congr rfl fun j _ => by push_cast; ring
  rw [e2]
  refine h.trans (le_of_eq ?_)
  rw [abs_mul, mul_pow, hk.pow_abs (trunc Y L ω)]; ring

end Integrals

/-! ## The Gaussian side -/

/-- Independent centred Gaussians of variances `v`. -/
noncomputable def gauss (v : ι → ℝ≥0) : Measure (ι → ℝ) := Measure.pi fun p => gaussianReal 0 (v p)

instance (v : ι → ℝ≥0) : IsProbabilityMeasure (gauss v) := by unfold gauss; infer_instance

theorem integral_exp_gaussian (v : ℝ≥0) (t : ℝ) :
    ∫ x, exp (I * (t * x : ℝ)) ∂(gaussianReal 0 v) = exp (-((t ^ 2 * v / 2 : ℝ) : ℂ)) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) t
  rw [charFun_apply_real] at h
  calc _ = ∫ x : ℝ, exp (t * x * I) ∂(gaussianReal 0 v) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; congr 1; push_cast; ring
    _ = _ := by rw [h]; congr 1; push_cast; ring

theorem integral_exp_gauss (v : ι → ℝ≥0) (lam : ι → ℝ) :
    ∫ z, exp (I * (∑ p, lam p * z p : ℝ)) ∂(gauss v) = exp (-(((∑ p, lam p ^ 2 * v p) / 2 : ℝ) : ℂ)) := by
  have e : ∀ z : ι → ℝ, exp (I * (∑ p, lam p * z p : ℝ)) = ∏ p, exp (I * (lam p * z p : ℝ)) := by
    intro z; rw [← Complex.exp_sum, Complex.ofReal_sum, mul_sum]
  simp only [e]
  rw [gauss, integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun p x => exp (I * (lam p * x : ℝ)))]
  simp only [integral_exp_gaussian]
  rw [← Complex.exp_sum]
  congr 1
  rw [sum_neg_distrib, ← Complex.ofReal_sum, sum_div]

theorem integral_exp_psi_le (v : ℝ≥0) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ∫ x, Real.exp (s * psi L x) ∂(gaussianReal 0 v) ≤ Real.exp (s ^ 2 * v / 2) := by
  have hb : ∀ s : ℝ, Integrable (fun x => Real.exp (s * psi L x)) (gaussianReal 0 v) := by
    intro s
    refine integrable_of_bound ?_ (Real.exp (|s| * L)) fun x => ?_
    · exact (Real.continuous_exp.comp ((continuous_psi L).const_mul s)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_psi_le' hL x) (abs_nonneg s)
  have hsymm : ∫ x, Real.exp (s * psi L x) ∂(gaussianReal 0 v) = ∫ x, Real.exp (-s * psi L x) ∂(gaussianReal 0 v) := by
    have h1 : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h1]
    rw [integral_map (φ := fun x : ℝ => -x) (f := fun x => Real.exp (s * psi L x)) measurable_neg.aemeasurable
      (Real.continuous_exp.comp ((continuous_psi L).const_mul s)).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [psi, neg_div, Real.sin_neg]; ring_nf
  have hmgf : ∀ s : ℝ, ∫ x, Real.exp (s * x) ∂(gaussianReal 0 v) = Real.exp (s ^ 2 * v / 2) := by
    intro s
    have h := mgf_gaussianReal (p := gaussianReal 0 v) (X := id) (μ := 0) (v := v) ⟨aemeasurable_id, Measure.map_id⟩ s
    rw [mgf] at h
    simp only [id] at h
    rw [h]; congr 1; ring
  have hi : ∀ s : ℝ, Integrable (fun x => Real.exp (s * x)) (gaussianReal 0 v) := integrable_exp_mul_gaussianReal
  calc _ = ∫ x, (Real.exp (s * psi L x) + Real.exp (-s * psi L x)) / 2 ∂(gaussianReal 0 v) := by
        rw [integral_div, integral_add (hb s) (hb (-s)), ← hsymm]; ring
    _ ≤ ∫ x, (Real.exp (s * x) + Real.exp (-s * x)) / 2 ∂(gaussianReal 0 v) := by
        refine integral_mono (((hb s).add (hb (-s))).div_const 2) (((hi s).add (hi (-s))).div_const 2) fun x => ?_
        have h := Real.cosh_le_cosh.2 (show |s * psi L x| ≤ |s * x| by
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (abs_psi_le hL x) (abs_nonneg s))
        rw [Real.cosh_eq, Real.cosh_eq, ← neg_mul, ← neg_mul] at h
        exact h
    _ = _ := by rw [integral_div, integral_add (hi s) (hi (-s)), hmgf, hmgf, neg_sq]; ring

theorem integral_exp_trunc_le (v : ι → ℝ≥0) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ∫ z, Real.exp (s * trunc (fun p (z : ι → ℝ) => z p) L z) ∂(gauss v) ≤ Real.exp (s ^ 2 * (∑ p, (v p : ℝ)) / 2) := by
  have e : ∀ z : ι → ℝ, Real.exp (s * trunc (fun p (z : ι → ℝ) => z p) L z) = ∏ p, Real.exp (s * psi L (z p)) := by
    intro z; rw [← Real.exp_sum, trunc, mul_sum]
  simp only [e]
  rw [gauss, integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun p x => Real.exp (s * psi L x))]
  calc _ ≤ ∏ p, Real.exp (s ^ 2 * v p / 2) :=
        prod_le_prod₀ (fun p _ => integral_nonneg fun x => (Real.exp_pos _).le) fun p _ => integral_exp_psi_le (v p) hL s
    _ = _ := by rw [← Real.exp_sum, mul_sum, sum_div]

/-- The remainder of the Taylor formula on the Gaussian side does not depend on the number of variables. -/
theorem moment_gauss_le (v : ι → ℝ≥0) {L : ℝ} (hL : 0 < L) (u : ℝ) {k : ℕ} (hk : Even k) :
    |u| ^ k / (k.factorial : ℝ) * ∫ z, trunc (fun p (z : ι → ℝ) => z p) L z ^ k ∂(gauss v) ≤
      2 * (1 / 2) ^ k * Real.exp (2 * u ^ 2 * ∑ p, (v p : ℝ)) := by
  set G : (ι → ℝ) → ℝ := trunc (fun p (z : ι → ℝ) => z p) L with hG
  have hY : ∀ p, Measurable fun z : ι → ℝ => z p := fun p => measurable_pi_apply p
  have hb : ∀ s : ℝ, Integrable (fun z => Real.exp (s * G z)) (gauss v) := by
    intro s
    refine integrable_of_bound (Real.measurable_exp.comp ((measurable_trunc hY L).const_mul s)).aestronglyMeasurable
      (Real.exp (|s| * (Fintype.card ι * L))) fun z => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_trunc_le hL z) (abs_nonneg s)
  have hp : ∀ z, |u| ^ k / (k.factorial : ℝ) * G z ^ k ≤
      (1 / 2) ^ k * (Real.exp (2 * |u| * G z) + Real.exp (-(2 * |u|) * G z)) := by
    intro z
    have h1 := Real.pow_div_factorial_le_exp (2 * |u| * |G z|) (by positivity) k
    have h2 : Real.exp (2 * |u| * |G z|) ≤ Real.exp (2 * |u| * G z) + Real.exp (-(2 * |u|) * G z) := by
      rcases abs_choice (G z) with h | h
      · rw [h]; have := Real.exp_pos (-(2 * |u|) * G z); linarith
      · rw [h, mul_neg, ← neg_mul]; have := Real.exp_pos (2 * |u| * G z); linarith
    have h3 : |u| ^ k / (k.factorial : ℝ) * G z ^ k = (1 / 2) ^ k * ((2 * |u| * |G z|) ^ k / (k.factorial : ℝ)) := by
      rw [mul_pow, mul_pow, hk.pow_abs (G z), one_div, inv_pow]; field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have hs : ∀ s : ℝ, s ^ 2 = 4 * u ^ 2 → ∫ z, Real.exp (s * G z) ∂(gauss v) ≤ Real.exp (2 * u ^ 2 * ∑ p, (v p : ℝ)) := by
    intro s hs
    refine (integral_exp_trunc_le v hL s).trans (le_of_eq ?_)
    rw [hs]; congr 1; ring
  rw [← integral_const_mul]
  calc _ ≤ ∫ z, (1 / 2) ^ k * (Real.exp (2 * |u| * G z) + Real.exp (-(2 * |u|) * G z)) ∂(gauss v) :=
        integral_mono ((integrable_trunc_pow hY hL k).const_mul _) (((hb _).add (hb _)).const_mul _) hp
    _ = (1 / 2) ^ k * ((∫ z, Real.exp (2 * |u| * G z) ∂(gauss v)) + ∫ z, Real.exp (-(2 * |u|) * G z) ∂(gauss v)) := by
        rw [integral_const_mul, integral_add (hb _) (hb _)]
    _ ≤ (1 / 2) ^ k * (Real.exp (2 * u ^ 2 * ∑ p, (v p : ℝ)) + Real.exp (2 * u ^ 2 * ∑ p, (v p : ℝ))) := by
        gcongr
        · exact hs _ (by rw [mul_pow, sq_abs]; ring)
        · exact hs _ (by rw [neg_sq, mul_pow, sq_abs]; ring)
    _ = _ := by ring

theorem integral_cut_le (v : ℝ≥0) {L : ℝ} (hL : 0 < L) (u : ℝ) :
    ∫ x, cut u L x ∂(gaussianReal 0 v) ≤ 2 * |u| * v / L := by
  have hsq : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
    have h := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])] at h
    simpa using h
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
    simpa using h
  calc _ ≤ ∫ x, 2 * |u| / L * x ^ 2 ∂(gaussianReal 0 v) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => cut_nonneg u L x) (hi.const_mul _)
          (Eventually.of_forall fun x => ?_)
        refine (min_le_right _ _).trans ?_
        calc _ ≤ |u| * (2 * x ^ 2 / L) := mul_le_mul_of_nonneg_left (abs_sub_psi_le hL x) (abs_nonneg u)
          _ = _ := by ring
    _ = _ := by rw [integral_const_mul, hsq]; ring

/-! ## The limit theorem -/

/-- If all subfamilies of at most `k` variables are asymptotically independent Gaussians, the characteristic function of the
whole sum is close to the Gaussian one, uniformly in the number of variables. -/
theorem eventually_norm_charFun_sub_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (Y : ∀ n, ι → Ω n → ℝ) (hY : ∀ n p, Measurable (Y n p)) (v : ι → ℝ≥0)
    {k : ℕ} (hk : Even k) (hk0 : 0 < k)
    (h : ∀ (s : Finset ι) (lam : ι → ℝ), s.card ≤ k → (∀ p ∉ s, lam p = 0) →
      Tendsto (fun n => ∫ ω, exp (I * (∑ p, lam p * Y n p ω : ℝ)) ∂(μ n)) atTop
        (𝓝 (exp (-(((∑ p, lam p ^ 2 * v p) / 2 : ℝ) : ℂ)))))
    (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖(∫ ω, exp (I * (u * ∑ p, Y n p ω : ℝ)) ∂(μ n)) - exp (-((u ^ 2 * (∑ p, (v p : ℝ)) / 2 : ℝ) : ℂ))‖ ≤
      4 * (1 / 2) ^ k * Real.exp (2 * u ^ 2 * ∑ p, (v p : ℝ)) + ε := by
  set V : ℝ := ∑ p, (v p : ℝ) with hV
  have hV0 : 0 ≤ V := sum_nonneg fun p _ => (v p).2
  -- the level of truncation
  obtain ⟨L, hL, hLε⟩ : ∃ L : ℝ, 0 < L ∧ 2 * (2 * |u| * V / L) < ε := by
    refine ⟨4 * |u| * V / ε + 1, by positivity, ?_⟩
    have h1 : 0 < 4 * |u| * V / ε + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ h1]
    have : ε * (4 * |u| * V / ε + 1) = 4 * |u| * V + ε := by field_simp
    rw [this]; linarith
  let z : ι → (ι → ℝ) → ℝ := fun p z => z p
  have hz : ∀ p, Measurable (z p) := fun p => measurable_pi_apply p
  -- joint moments
  have hmom : ∀ j ≤ k, Tendsto (fun n => ∫ ω, trunc (Y n) L ω ^ j ∂(μ n)) atTop (𝓝 (∫ x, trunc z L x ^ j ∂(gauss v))) := by
    intro j hj
    have e : ∀ n, ∫ ω, trunc (Y n) L ω ^ j ∂(μ n) = ∑ q : Fin j → ι, ∫ ω, ∏ i, psi L (Y n (q i) ω) ∂(μ n) :=
      fun n => integral_trunc_pow (hY n) hL j
    simp only [e, integral_trunc_pow hz hL j]
    refine tendsto_finsetSum _ fun q _ => ?_
    have h1 : Tendsto (fun n => ((∫ ω, ∏ i, psi L (Y n (q i) ω) ∂(μ n) : ℝ) : ℂ)) atTop
        (𝓝 ((∫ x, ∏ i, psi L (z (q i) x) ∂(gauss v) : ℝ) : ℂ)) := by
      have e1 : ∀ n, ((∫ ω, ∏ i, psi L (Y n (q i) ω) ∂(μ n) : ℝ) : ℂ) = _ := fun n => integral_prod_psi (hY n) L q
      simp only [e1, integral_prod_psi hz L q]
      refine tendsto_finsetSum _ fun t _ => Tendsto.const_mul _ ?_
      have h2 := h (univ.image q) (freq L q t) (card_image_le.trans (by simpa using hj)) fun p hp => freq_eq_zero t hp
      rwa [← integral_exp_gauss v (freq L q t)] at h2
    have h3 := (Complex.continuous_re.tendsto _).comp h1
    simpa [Function.comp_def] using h3
  -- one variable at a time
  have hcut : ∀ p, Tendsto (fun n => ∫ ω, cut u L (Y n p ω) ∂(μ n)) atTop (𝓝 (∫ x, cut u L x ∂(gaussianReal 0 (v p)))) := by
    intro p
    have hd : TendstoInDistribution (fun n => Y n p) atTop (id : ℝ → ℝ) μ (gaussianReal 0 (v p)) := by
      refine TendstoInDistribution.of_tendsto_charFun (fun n => (hY n p).aemeasurable) aemeasurable_id fun t => ?_
      have h1 := h {p} (fun p' => if p' = p then t else 0) (by rw [card_singleton]; exact hk0) fun p' hp' => if_neg (by simpa using hp')
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h1
      rw [← integral_exp_gaussian] at h1
      have e1 : ∀ n, charFun ((μ n).map (Y n p)) t = ∫ ω, exp (I * (t * Y n p ω : ℝ)) ∂(μ n) := by
        intro n
        rw [charFun_apply_real, integral_map (hY n p).aemeasurable (by fun_prop)]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only; congr 1; push_cast; ring
      have e2 : charFun ((gaussianReal 0 (v p)).map id) t = ∫ x, exp (I * (t * x : ℝ)) ∂(gaussianReal 0 (v p)) := by
        rw [Measure.map_id, charFun_apply_real]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only; congr 1; push_cast; ring
      simp only [e1, e2]
      exact h1
    have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hd.tendsto)
      (BoundedContinuousFunction.ofNormedAddCommGroup (cut u L) (continuous_cut u L) 2 fun x => by
        rw [Real.norm_of_nonneg (cut_nonneg _ _ _)]; exact min_le_left _ _)
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, ProbabilityMeasure.coe_mk, Measure.map_id] at h2
    refine h2.congr fun n => ?_
    exact integral_map (hY n p).aemeasurable (continuous_cut u L).aestronglyMeasurable
  -- the bound, for every `n`
  let R : ℕ → ℝ := fun n => (∑ p, ∫ ω, cut u L (Y n p ω) ∂(μ n)) +
    (‖∑ j ∈ range k, (I * u) ^ j / (j.factorial : ℂ) *
      (((∫ ω, trunc (Y n) L ω ^ j ∂(μ n) : ℝ) : ℂ) - ((∫ x, trunc z L x ^ j ∂(gauss v) : ℝ) : ℂ))‖ +
      |u| ^ k / (k.factorial : ℝ) * ∫ ω, trunc (Y n) L ω ^ k ∂(μ n)) +
    (|u| ^ k / (k.factorial : ℝ) * (∫ x, trunc z L x ^ k ∂(gauss v)) + ∑ p, ∫ x, cut u L x ∂(gaussianReal 0 (v p)))
  have hR : ∀ n, ‖(∫ ω, exp (I * (u * ∑ p, Y n p ω : ℝ)) ∂(μ n)) - exp (-((u ^ 2 * V / 2 : ℝ) : ℂ))‖ ≤ R n := by
    intro n
    have h1 := norm_charFun_trunc_le (μ := μ n) (hY n) u L
    have h2 := norm_charFun_taylor_le (μ := μ n) (hY n) hL u hk
    have h3 := norm_charFun_taylor_le (μ := gauss v) hz hL u hk
    have h4 := norm_charFun_trunc_le (μ := gauss v) hz u L
    have e1 : ∫ x, exp (I * (u * ∑ p, z p x : ℝ)) ∂(gauss v) = exp (-((u ^ 2 * V / 2 : ℝ) : ℂ)) := by
      have := integral_exp_gauss v fun _ => u
      simp only [← mul_sum] at this
      exact this
    have e2 : ∀ p, ∫ x, cut u L (z p x) ∂(gauss v) = ∫ x, cut u L x ∂(gaussianReal 0 (v p)) := fun p =>
      integral_comp_eval (μ := fun p => gaussianReal 0 (v p)) (continuous_cut u L).aestronglyMeasurable
    rw [e1] at h4
    simp only [e2] at h4
    set A := ∫ ω, exp (I * (u * ∑ p, Y n p ω : ℝ)) ∂(μ n)
    set A' := ∫ ω, exp (I * (u * trunc (Y n) L ω : ℝ)) ∂(μ n)
    set T := ∑ j ∈ range k, (I * u) ^ j / (j.factorial : ℂ) * ((∫ ω, trunc (Y n) L ω ^ j ∂(μ n) : ℝ) : ℂ)
    set T' := ∑ j ∈ range k, (I * u) ^ j / (j.factorial : ℂ) * ((∫ x, trunc z L x ^ j ∂(gauss v) : ℝ) : ℂ)
    set G' := ∫ x, exp (I * (u * trunc z L x : ℝ)) ∂(gauss v)
    set G := exp (-((u ^ 2 * V / 2 : ℝ) : ℂ))
    have e3 : ∑ j ∈ range k, (I * u) ^ j / (j.factorial : ℂ) *
        (((∫ ω, trunc (Y n) L ω ^ j ∂(μ n) : ℝ) : ℂ) - ((∫ x, trunc z L x ^ j ∂(gauss v) : ℝ) : ℂ)) = T - T' := by
      simp only [T, T', mul_sub, sum_sub_distrib]
    have e4 : A - G = (A - A') + ((T - T') + (A' - T)) + (-(G' - T') + -(G - G')) := by ring
    simp only [R]
    rw [e3, e4]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans
      (add_le_add le_rfl h2)))) ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [norm_neg]; exact h3
    · rw [norm_neg]; exact h4
  -- its limit
  have hlim : Tendsto R atTop (𝓝 ((∑ p, ∫ x, cut u L x ∂(gaussianReal 0 (v p))) +
      (0 + |u| ^ k / (k.factorial : ℝ) * ∫ x, trunc z L x ^ k ∂(gauss v)) +
      (|u| ^ k / (k.factorial : ℝ) * (∫ x, trunc z L x ^ k ∂(gauss v)) + ∑ p, ∫ x, cut u L x ∂(gaussianReal 0 (v p))))) := by
    refine (Tendsto.add (tendsto_finsetSum _ fun p _ => hcut p) (Tendsto.add ?_ ((hmom k le_rfl).const_mul _))).add_const _
    have h0 : Tendsto (fun n => ∑ j ∈ range k, (I * u) ^ j / (j.factorial : ℂ) *
        (((∫ ω, trunc (Y n) L ω ^ j ∂(μ n) : ℝ) : ℂ) - ((∫ x, trunc z L x ^ j ∂(gauss v) : ℝ) : ℂ))) atTop
        (𝓝 (∑ j ∈ range k, (I * u) ^ j / (j.factorial : ℂ) * 0)) := by
      refine tendsto_finsetSum _ fun j hj => Tendsto.const_mul _ ?_
      have h1 := (Complex.continuous_ofReal.tendsto _).comp (hmom j (mem_range.1 hj).le)
      have h2 := h1.sub_const ((∫ x, trunc z L x ^ j ∂(gauss v) : ℝ) : ℂ)
      rwa [sub_self] at h2
    simpa using h0.norm
  have hsmall : ∑ p, ∫ x, cut u L x ∂(gaussianReal 0 (v p)) ≤ 2 * |u| * V / L := by
    calc _ ≤ ∑ p, 2 * |u| * v p / L := sum_le_sum fun p _ => integral_cut_le (v p) hL u
      _ = _ := by rw [hV, mul_sum, sum_div]
  have hg := moment_gauss_le v hL u hk
  have hlt : (∑ p, ∫ x, cut u L x ∂(gaussianReal 0 (v p))) +
      (0 + |u| ^ k / (k.factorial : ℝ) * ∫ x, trunc z L x ^ k ∂(gauss v)) +
      (|u| ^ k / (k.factorial : ℝ) * (∫ x, trunc z L x ^ k ∂(gauss v)) + ∑ p, ∫ x, cut u L x ∂(gaussianReal 0 (v p))) <
      4 * (1 / 2) ^ k * Real.exp (2 * u ^ 2 * V) + ε := by
    have hg' : |u| ^ k / (k.factorial : ℝ) * (∫ x, trunc z L x ^ k ∂(gauss v)) ≤
      2 * (1 / 2) ^ k * Real.exp (2 * u ^ 2 * V) := hg
    linarith
  filter_upwards [hlim.eventually_lt_const hlt] with n hn
  exact (hR n).trans hn.le

end Schedules.Limit
