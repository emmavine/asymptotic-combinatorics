module

public import BoundedDegree.Local.ZeroFree.Plan
public import BoundedDegree.Local.Polymers.Gaussian

@[expose] public section

/-!
# The site measure `Λ_x ⊗ γ` and the bounds on its vertex functions
-/

namespace BoundedDegree.Local.Polymers

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree.Local
open scoped Real Classical

noncomputable section

/-! ## Constants (depending on `Δ` only) -/

def R0 (Δ : ℕ) : ℝ := 4 * Real.sqrt Δ
def Tt (Δ : ℕ) : ℝ := (1 / 2) ^ Δ * Real.exp (-(2 * Δ))
def P1 (Δ : ℕ) : ℝ := 2 * Real.exp (R0 Δ) / Tt Δ
def C1 (Δ : ℕ) : ℝ := R0 Δ + P1 Δ * R0 Δ + 1
def K0 (Δ : ℕ) : ℝ := P1 Δ * C1 Δ ^ 2 + 1
def C2 (Δ : ℕ) : ℝ := 2 * (C1 Δ + 2 * K0 Δ ^ 2)
def C3 (Δ : ℕ) : ℝ := 72 * Real.exp 1 * Real.exp (C2 Δ) * P1 Δ
def kap (Δ : ℕ) : ℝ := 1 / (16 * K0 Δ ^ 2 + 16)

lemma R0_nonneg (Δ : ℕ) : 0 ≤ R0 Δ := by unfold R0; positivity
lemma Tt_pos (Δ : ℕ) : 0 < Tt Δ := by unfold Tt; positivity
lemma P1_pos (Δ : ℕ) : 0 < P1 Δ := by
  unfold P1; exact div_pos (by positivity) (Tt_pos Δ)
lemma C1_ge (Δ : ℕ) : 1 ≤ C1 Δ := by
  unfold C1
  have := R0_nonneg Δ
  have := mul_nonneg (P1_pos Δ).le this
  linarith
lemma K0_ge (Δ : ℕ) : 1 ≤ K0 Δ := by
  unfold K0
  have := mul_nonneg (P1_pos Δ).le (sq_nonneg (C1 Δ))
  linarith
lemma C2_nonneg (Δ : ℕ) : 0 ≤ C2 Δ := by
  unfold C2
  have := C1_ge Δ
  have := sq_nonneg (K0 Δ)
  linarith
lemma C3_pos (Δ : ℕ) : 0 < C3 Δ := by
  unfold C3
  have := P1_pos Δ
  positivity
lemma kap_pos (Δ : ℕ) : 0 < kap Δ := by unfold kap; positivity

/-! ## The site data -/

/-- The hypotheses on the local measure. -/
structure Loc0 (Δ j a : ℕ) (x : ℝ) : Prop where
  a1 : 1 ≤ a
  aΔ : a ≤ Δ
  aj : 4 * a ≤ j
  x1 : |x| ≤ 1
  ψ : ‖psi j a x - 1‖ ≤ 1 / 2

def Xi (j a : ℕ) (φ : ℝ) : ℂ := xi (a / j) j (circ φ)
def rho (j a : ℕ) (x : ℝ) (φ : ℝ) : ℂ := dens (a / j) j a φ * cexp (x * Xi j a φ) / psi j a x
def mm (j a : ℕ) (x : ℝ) : ℂ := ∫ φ, rho j a x φ * Xi j a φ ∂arc
def eta (j a : ℕ) (x : ℝ) (φ : ℝ) : ℂ := Xi j a φ - mm j a x
def VV (j a : ℕ) (x : ℝ) : ℂ := ∫ φ, rho j a x φ * eta j a x φ ^ 2 ∂arc
def sig (j a : ℕ) (x : ℝ) : ℂ := VV j a x ^ (((2:ℕ) : ℂ)⁻¹)
def zet (j a : ℕ) (x : ℝ) (φ z : ℝ) : ℂ := eta j a x φ + I * sig j a x * z

lemma sig_sq (j a : ℕ) (x : ℝ) : sig j a x ^ 2 = VV j a x := Complex.cpow_nat_inv_pow _ two_ne_zero

variable {Δ j a : ℕ} {x : ℝ} (h : Loc0 Δ j a x)
include h

lemma j_pos : 0 < j := by have := h.aj; have := h.a1; omega

lemma p_lt : (a : ℝ) / j < 1 / 2 := by
  have hj : (0:ℝ) < j := by exact_mod_cast j_pos h
  rw [div_lt_iff₀ hj]
  have : (4 : ℝ) * a ≤ j := by exact_mod_cast h.aj
  have : (1 : ℝ) ≤ a := by exact_mod_cast h.a1
  linarith

lemma psi_ge : 1 / 2 ≤ ‖psi j a x‖ := by
  have := norm_sub_norm_le (1 : ℂ) (psi j a x)
  rw [norm_one, norm_sub_rev] at this
  linarith [h.ψ]

lemma psi_ne : psi j a x ≠ 0 := fun e => by
  have := psi_ge h; rw [e, norm_zero] at this; linarith

lemma Xi_le (φ : ℝ) : ‖Xi j a φ‖ ≤ R0 Δ := by
  refine (norm_xi_le h.aj (j_pos h) φ).trans ?_
  unfold R0
  have : Real.sqrt a ≤ Real.sqrt Δ := Real.sqrt_le_sqrt (by exact_mod_cast h.aΔ)
  linarith

lemma cont_Xi : Continuous (Xi j a) := continuous_xi (p_lt h)

lemma cont_rho : Continuous (rho j a x) := by
  unfold rho
  exact ((continuous_dens (p_lt h)).mul (Complex.continuous_exp.comp
    (continuous_const.mul (cont_Xi h)))).div_const _

lemma cont_eta : Continuous (eta j a x) := (cont_Xi h).sub continuous_const

lemma rho_le (φ : ℝ) : ‖rho j a x φ‖ ≤ P1 Δ / (2 * π) := by
  have hθ : Tt Δ ≤ theta (a / j) j a := by
    refine le_trans ?_ (theta_ge h.a1 h.aj)
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h.aΔ
    · refine Real.exp_le_exp.2 ?_
      have : (a : ℝ) ≤ Δ := by exact_mod_cast h.aΔ
      linarith
  have T0 := Tt_pos Δ
  have hd : ‖dens (a / j) j a φ‖ ≤ 1 / (2 * π * Tt Δ) := by
    have hp2 := p_lt h
    have hp0 : (0:ℝ) ≤ a / j := by positivity
    have θ0 : 0 < theta (a / j) j a := lt_of_lt_of_le T0 hθ
    unfold dens
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_inv, norm_circ, inv_one, one_pow, mul_one,
      Complex.norm_of_nonneg (by positivity)]
    refine div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) ?_) (by positivity)
      (mul_le_mul_of_nonneg_left hθ (by positivity))
    unfold denom
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_circ, mul_one, Complex.norm_of_nonneg (by linarith),
      Complex.norm_of_nonneg hp0]
    linarith
  have he : ‖cexp (x * Xi j a φ)‖ ≤ Real.exp (R0 Δ) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul h.x1 (Xi_le h φ) (norm_nonneg _) zero_le_one
    linarith
  unfold rho
  rw [norm_div, norm_mul, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (psi_ge h))]
  refine (mul_le_mul hd he (norm_nonneg _) (by positivity)).trans ?_
  have h0 : 0 ≤ P1 Δ / (2 * π) := div_nonneg (P1_pos Δ).le (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (psi_ge h) h0)
  unfold P1
  have := Real.pi_ne_zero
  field_simp

lemma int_arc_le {f : ℝ → ℂ} (cf : Continuous f) {M : ℝ} (hM : ∀ φ, ‖f φ‖ ≤ M) (M0 : 0 ≤ M) :
    Integrable (fun φ => rho j a x φ * f φ) arc ∧ ∫ φ, ‖rho j a x φ‖ * ‖f φ‖ ∂arc ≤ P1 Δ * M
      ∧ ‖∫ φ, rho j a x φ * f φ ∂arc‖ ≤ P1 Δ * M := by
  have i : Integrable (fun φ => rho j a x φ * f φ) arc := by
    unfold arc; exact ((cont_rho h).mul cf).integrableOn_Ioc
  have i' : Integrable (fun φ => ‖rho j a x φ‖ * ‖f φ‖) arc := by
    simpa only [norm_mul] using i.norm
  have hm : arc.real Set.univ = 2 * π := by
    unfold arc
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
    ring
  have b : ∫ φ, ‖rho j a x φ‖ * ‖f φ‖ ∂arc ≤ P1 Δ * M := by
    refine (integral_mono i' (integrable_const (P1 Δ / (2 * π) * M)) fun φ =>
      mul_le_mul (rho_le h φ) (hM φ) (norm_nonneg _) (div_nonneg (P1_pos Δ).le (by positivity))).trans
      (le_of_eq ?_)
    rw [integral_const, hm, smul_eq_mul]
    have := Real.pi_ne_zero
    field_simp
  refine ⟨i, b, (norm_integral_le_integral_norm _).trans ?_⟩
  simpa only [norm_mul] using b

lemma int_rho : ∫ φ, rho j a x φ ∂arc = 1 := by
  unfold rho
  rw [integral_div]
  exact div_self (psi_ne h)

lemma mm_le : ‖mm j a x‖ ≤ P1 Δ * R0 Δ := (int_arc_le h (cont_Xi h) (Xi_le h) (R0_nonneg Δ)).2.2

lemma eta_le (φ : ℝ) : ‖eta j a x φ‖ ≤ C1 Δ := by
  refine (norm_sub_le _ _).trans ?_
  unfold C1
  linarith [Xi_le h φ, mm_le h]

lemma VV_le : ‖VV j a x‖ ≤ K0 Δ := by
  have C10 : 0 ≤ C1 Δ := le_trans zero_le_one (C1_ge Δ)
  refine ((int_arc_le h (f := fun φ => eta j a x φ ^ 2) ((cont_eta h).pow 2) (M := C1 Δ ^ 2)
    (fun φ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (eta_le h φ) 2)
    (sq_nonneg _)).2.2).trans ?_
  unfold K0; linarith

lemma sig_le : ‖sig j a x‖ ≤ K0 Δ := by
  have h1 : ‖sig j a x‖ ^ 2 ≤ K0 Δ := by
    rw [← norm_pow, sig_sq]; exact VV_le h
  nlinarith [K0_ge Δ, norm_nonneg (sig j a x), sq_nonneg (‖sig j a x‖ - K0 Δ)]

lemma zet_le (φ z : ℝ) : ‖zet j a x φ z‖ ≤ C1 Δ + K0 Δ * |z| := by
  refine (norm_add_le _ _).trans (add_le_add (eta_le h φ) ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (sig_le h) (abs_nonneg _)

lemma exp_zet (φ : ℝ) {r : ℝ} (r1 : 1 ≤ r) :
    Integrable (fun z => Real.exp (‖zet j a x φ z‖ * r)) γ ∧
      ∫ z, Real.exp (‖zet j a x φ z‖ * r) ∂γ ≤ 2 * Real.exp ((C1 Δ + 2 * K0 Δ ^ 2) * r ^ 2) := by
  have C10 : 0 ≤ C1 Δ := le_trans zero_le_one (C1_ge Δ)
  have K00 : 0 ≤ K0 Δ := le_trans zero_le_one (K0_ge Δ)
  have le : ∀ z : ℝ, Real.exp (‖zet j a x φ z‖ * r)
      ≤ Real.exp ((C1 Δ + 2 * K0 Δ ^ 2) * r ^ 2) * Real.exp (1 / 8 * z ^ 2) := by
    intro z
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right (zet_le h φ z) (le_trans zero_le_one r1)
    have h2 : C1 Δ * r ≤ C1 Δ * r ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) C10
    have h3 : K0 Δ * |z| * r ≤ 1 / 8 * z ^ 2 + 2 * K0 Δ ^ 2 * r ^ 2 := by
      nlinarith [sq_nonneg (|z| - 4 * K0 Δ * r), sq_abs z]
    nlinarith
  obtain ⟨i8, b8⟩ := int_exp_sq (c := 1 / 8) (by norm_num)
  have i : Integrable (fun z => Real.exp (‖zet j a x φ z‖ * r)) γ := by
    refine (i8.const_mul (Real.exp ((C1 Δ + 2 * K0 Δ ^ 2) * r ^ 2))).mono' ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · exact Continuous.aestronglyMeasurable (by unfold zet; fun_prop)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact le z
  refine ⟨i, (integral_mono i (i8.const_mul _) le).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left b8 (Real.exp_pos _).le).trans (le_of_eq (mul_comm _ _))

omit h in
def kk (j a : ℕ) (x : ℝ) (n : ℕ) (w : ℂ) (φ : ℝ) : ℂ := ∫ z, zet j a x φ z ^ n * cexp (zet j a x φ z * w) ∂γ

omit h in
def ff (j a : ℕ) (x : ℝ) (n : ℕ) (w : ℂ) : ℂ := ∫ φ, rho j a x φ * kk j a x n w φ ∂arc

lemma pow_exp_bound (φ z : ℝ) (n : ℕ) (w : ℂ) :
    ‖zet j a x φ z ^ n‖ * Real.exp (‖zet j a x φ z‖ * ‖w‖)
      ≤ n.factorial * Real.exp (‖zet j a x φ z‖ * (1 + ‖w‖)) := by
  have h1 : ‖zet j a x φ z‖ ^ n ≤ n.factorial * Real.exp ‖zet j a x φ z‖ := by
    have := Real.pow_div_factorial_le_exp _ (norm_nonneg (zet j a x φ z)) n
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  rw [norm_pow, mul_add, mul_one, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

lemma r_bound (w : ℂ) : Real.exp ((C1 Δ + 2 * K0 Δ ^ 2) * (1 + ‖w‖) ^ 2)
    ≤ Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 ≤ C1 Δ + 2 * K0 Δ ^ 2 := by
    have := C1_ge Δ; have := sq_nonneg (K0 Δ); linarith
  have : (1 + ‖w‖) ^ 2 ≤ 2 * (1 + ‖w‖ ^ 2) := by nlinarith [sq_nonneg (‖w‖ - 1)]
  refine (mul_le_mul_of_nonneg_left this h0).trans (le_of_eq ?_)
  unfold C2; ring

lemma int_pow_zet (φ : ℝ) (n : ℕ) (w : ℂ) :
    Integrable (fun z => zet j a x φ z ^ n * cexp (zet j a x φ z * w)) γ ∧
    ∫ z, ‖zet j a x φ z ^ n‖ * Real.exp (‖zet j a x φ z‖ * ‖w‖) ∂γ
      ≤ n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2))) := by
  obtain ⟨i, b⟩ := exp_zet h φ (r := 1 + ‖w‖) (by linarith [norm_nonneg w])
  have le := fun z => pow_exp_bound h φ z n w
  have i' : Integrable (fun z => ‖zet j a x φ z ^ n‖ * Real.exp (‖zet j a x φ z‖ * ‖w‖)) γ := by
    refine (i.const_mul (n.factorial : ℝ)).mono' (Continuous.aestronglyMeasurable (by unfold zet; fun_prop))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact le z
  refine ⟨i'.mono' (Continuous.aestronglyMeasurable (by unfold zet; fun_prop))
    (Filter.Eventually.of_forall fun z => ?_), ?_⟩
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_)) (norm_nonneg _)
    rw [norm_mul]
  · refine (integral_mono i' (i.const_mul _) le).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (b.trans (mul_le_mul_of_nonneg_left (r_bound h w) zero_le_two)) (Nat.cast_nonneg _)

lemma norm_kk_int (φ : ℝ) (n : ℕ) (w : ℂ) :
    ∫ z, ‖zet j a x φ z ^ n * cexp (zet j a x φ z * w)‖ ∂γ
      ≤ n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2))) := by
  obtain ⟨i, b⟩ := int_pow_zet h φ n w
  refine le_trans ?_ b
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · obtain ⟨i2, _⟩ := exp_zet h φ (r := 1 + ‖w‖) (by linarith [norm_nonneg w])
    refine (i2.const_mul (n.factorial : ℝ)).mono' (Continuous.aestronglyMeasurable (by unfold zet; fun_prop))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact pow_exp_bound h φ z n w
  · show ‖_‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_)) (norm_nonneg _)
    rw [norm_mul]

lemma cont_kk (n : ℕ) (w : ℂ) : StronglyMeasurable (kk j a x n w) := by
  refine StronglyMeasurable.integral_prod_right (f := fun φ z =>
    zet j a x φ z ^ n * cexp (zet j a x φ z * w)) (Continuous.stronglyMeasurable ?_)
  have := cont_eta h
  unfold zet Function.uncurry
  fun_prop

lemma norm_kk (φ : ℝ) (n : ℕ) (w : ℂ) :
    ‖kk j a x n w φ‖ ≤ n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2))) :=
  (norm_integral_le_integral_norm _).trans (norm_kk_int h φ n w)

/-- `∫ z ∂γ = 0`, `∫ z² ∂γ = 1`. -/
lemma gauss_moments : ∫ z, (z:ℂ) ∂γ = 0 ∧ ∫ z, (z:ℂ) ^ 2 ∂γ = 1 := by
  have m1 : ∫ z, z ∂γ = 0 := integral_id_gaussianReal
  have m2 : ∫ z, z ^ 2 ∂γ = 1 := by
    have v := variance_of_integral_eq_zero (X := fun z : ℝ => z) (μ := γ) measurable_id.aemeasurable m1
    rw [← v, variance_fun_id_gaussianReal]
    simp
  constructor
  · rw [integral_complex_ofReal, m1, Complex.ofReal_zero]
  · simp only [← Complex.ofReal_pow]
    rw [integral_complex_ofReal, m2, Complex.ofReal_one]

omit h in
lemma int_z : Integrable (fun z : ℝ => (z:ℂ)) γ ∧ Integrable (fun z : ℝ => (z:ℂ) ^ 2) γ := by
  have a : MemLp (id : ℝ → ℝ) 2 γ := memLp_id_gaussianReal' 2 (by simp)
  have i1 : Integrable (fun z : ℝ => z) γ := a.integrable one_le_two
  have i2 : Integrable (fun z : ℝ => z ^ 2) γ := a.integrable_sq
  refine ⟨i1.ofReal, ?_⟩
  exact (i2.ofReal (𝕜 := ℂ)).congr (Filter.Eventually.of_forall fun z => Complex.ofReal_pow z 2)

/-- The first moments of `ζ` under the site measure: `1, 0, 0`. -/
lemma moments (m : ℕ) (hm : m ≤ 2) :
    ∫ φ, rho j a x φ * ∫ z, zet j a x φ z ^ m ∂γ ∂arc = if m = 0 then 1 else 0 := by
  obtain ⟨g1, g2⟩ := gauss_moments h
  obtain ⟨i1, i2⟩ := int_z
  have C10 : 0 ≤ C1 Δ := le_trans zero_le_one (C1_ge Δ)
  have eint := int_arc_le h (cont_eta h) (eta_le h) C10
  have eint2 := int_arc_le h (f := fun φ => eta j a x φ ^ 2) ((cont_eta h).pow 2) (M := C1 Δ ^ 2)
    (fun φ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (eta_le h φ) 2) (sq_nonneg _)
  have rint : Integrable (rho j a x) arc := by unfold arc; exact (cont_rho h).integrableOn_Ioc
  have e0 : ∫ φ, rho j a x φ * eta j a x φ ∂arc = 0 := by
    have i := (int_arc_le h (cont_Xi h) (Xi_le h) (R0_nonneg Δ)).1
    simp only [eta, mul_sub]
    rw [integral_sub i (rint.mul_const _), integral_mul_const, int_rho h, one_mul]
    exact sub_self _
  interval_cases m
  · simp [int_rho h]
  · have : ∀ φ, ∫ z, zet j a x φ z ^ 1 ∂γ = eta j a x φ := by
      intro φ
      simp only [zet, pow_one]
      rw [integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, g1]
      simp
    simp only [this, e0, one_ne_zero, if_false]
  · have : ∀ φ, ∫ z, zet j a x φ z ^ 2 ∂γ = eta j a x φ ^ 2 - VV j a x := by
      intro φ
      have e : ∀ z : ℝ, zet j a x φ z ^ 2
          = eta j a x φ ^ 2 + (2 * eta j a x φ * I * sig j a x) * z - sig j a x ^ 2 * (z:ℂ) ^ 2 := by
        intro z
        unfold zet
        linear_combination (sig j a x ^ 2 * (z:ℂ) ^ 2) * Complex.I_sq
      simp only [e]
      have k1 : Integrable (fun z : ℝ => eta j a x φ ^ 2 + (2 * eta j a x φ * I * sig j a x) * z) γ :=
        (integrable_const _).add (i1.const_mul _)
      rw [integral_sub k1 (i2.const_mul _), integral_add (integrable_const _) (i1.const_mul _),
        integral_const_mul, integral_const_mul, g1, g2, sig_sq]
      simp
    simp only [this, mul_sub, two_ne_zero, if_false]
    rw [integral_sub eint2.1 (rint.mul_const _), integral_mul_const, int_rho h, one_mul]
    exact sub_self _

lemma int_ff (n : ℕ) (w : ℂ) : Integrable (fun φ => rho j a x φ * kk j a x n w φ) arc := by
  refine (integrable_const (P1 Δ / (2 * π) * (n.factorial * (2 * (Real.exp (C2 Δ)
    * Real.exp (C2 Δ * ‖w‖ ^ 2)))))).mono'
    (((cont_rho h).stronglyMeasurable.mul (cont_kk h n w)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun φ => ?_)
  rw [norm_mul]
  exact mul_le_mul (rho_le h φ) (norm_kk h φ n w) (norm_nonneg _)
    (div_nonneg (P1_pos Δ).le (by positivity))

lemma int_norm_le {F : ℝ → ℂ} {M : ℝ} (M0 : 0 ≤ M) (hF : ∀ φ, ‖F φ‖ ≤ M)
    (i : Integrable (fun φ => rho j a x φ * F φ) arc) : ∫ φ, ‖rho j a x φ * F φ‖ ∂arc ≤ P1 Δ * M := by
  have hm : arc.real Set.univ = 2 * π := by
    unfold arc
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
    ring
  refine (integral_mono i.norm (integrable_const (P1 Δ / (2 * π) * M)) fun φ => ?_).trans (le_of_eq ?_)
  · show ‖_‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (rho_le h φ) (hF φ) (norm_nonneg _) (div_nonneg (P1_pos Δ).le (by positivity))
  · rw [integral_const, hm, smul_eq_mul]
    have := Real.pi_ne_zero
    field_simp

/-- The vertex functions: `f_n(w) = δ_{n0} + O(w^{3-n})`. -/
lemma norm_ff_sub (n : ℕ) (w : ℂ) :
    ‖ff j a x n w - (if n = 0 then 1 else 0)‖
      ≤ ‖w‖ ^ (3 - n) * (P1 Δ * (6 * n.factorial * (2 * (Real.exp (C2 Δ)
          * Real.exp (C2 Δ * ‖w‖ ^ 2))))) := by
  set r := 3 - n with hr
  set E := 2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2)) with hE
  have E0 : 0 ≤ E := by positivity
  set S : ℝ → ℂ := fun φ => ∑ k ∈ range r, w ^ k / k.factorial * ∫ z, zet j a x φ z ^ (n + k) ∂γ with hS
  have ip : ∀ φ m, Integrable (fun z => zet j a x φ z ^ m) γ := by
    intro φ m
    have := (int_pow_zet h φ m 0).1
    simpa using this
  have rem : ∀ φ, ‖kk j a x n w φ - S φ‖ ≤ ‖w‖ ^ r * ((n + r).factorial * E) := by
    intro φ
    have e : kk j a x n w φ - S φ = ∫ z, zet j a x φ z ^ n * (cexp (zet j a x φ z * w)
        - ∑ k ∈ range r, (zet j a x φ z * w) ^ k / k.factorial) ∂γ := by
      have s : ∀ z : ℝ, zet j a x φ z ^ n * ∑ k ∈ range r, (zet j a x φ z * w) ^ k / k.factorial
          = ∑ k ∈ range r, w ^ k / k.factorial * zet j a x φ z ^ (n + k) := by
        intro z
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by rw [mul_pow, pow_add]; ring
      have iS : Integrable (fun z => ∑ k ∈ range r, w ^ k / k.factorial * zet j a x φ z ^ (n + k)) γ :=
        integrable_finsetSum _ fun k _ => (ip φ _).const_mul _
      simp only [mul_sub, s]
      rw [integral_sub (int_pow_zet h φ n w).1 iS, integral_finsetSum _ fun k _ => (ip φ _).const_mul _]
      simp only [kk, hS, integral_const_mul]
    rw [e]
    have le : ∀ z : ℝ, ‖zet j a x φ z ^ n * (cexp (zet j a x φ z * w)
        - ∑ k ∈ range r, (zet j a x φ z * w) ^ k / k.factorial)‖
        ≤ ‖w‖ ^ r * (‖zet j a x φ z ^ (n + r)‖ * Real.exp (‖zet j a x φ z‖ * ‖w‖)) := by
      intro z
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (norm_exp_sub_sum_le_norm_mul_exp _ _) (norm_nonneg _)).trans
        (le_of_eq ?_)
      rw [norm_mul, mul_pow, norm_pow, norm_pow, pow_add]
      ring
    have i1 : Integrable (fun z => ‖zet j a x φ z ^ (n + r)‖ * Real.exp (‖zet j a x φ z‖ * ‖w‖)) γ := by
      obtain ⟨i2, _⟩ := exp_zet h φ (r := 1 + ‖w‖) (by linarith [norm_nonneg w])
      refine (i2.const_mul ((n + r).factorial : ℝ)).mono'
        (Continuous.aestronglyMeasurable (by unfold zet; fun_prop))
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_exp_bound h φ z _ w
    refine (norm_integral_le_of_norm_le (i1.const_mul _) (Filter.Eventually.of_forall le)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (int_pow_zet h φ (n + r) w).2 (pow_nonneg (norm_nonneg _) _)
  have fac : ((n + r).factorial : ℝ) ≤ 6 * n.factorial := by
    have : (n + r).factorial ≤ 6 * n.factorial := by
      rcases le_or_gt 3 n with h3 | h3
      · have : r = 0 := by omega
        rw [this, add_zero]; omega
      · have : n + r = 3 := by omega
        rw [this]
        have := Nat.factorial_pos n
        show 6 ≤ 6 * n.factorial
        omega
    exact_mod_cast this
  have iS : Integrable (fun φ => rho j a x φ * S φ) arc := by
    have : (fun φ => rho j a x φ * S φ) = fun φ => ∑ k ∈ range r,
        w ^ k / k.factorial * (rho j a x φ * kk j a x (n + k) 0 φ) := by
      funext φ
      simp only [hS, mul_sum, kk, mul_zero, Complex.exp_zero, mul_one]
      exact sum_congr rfl fun k _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun k _ => (int_ff h _ _).const_mul _
  have vS : ∫ φ, rho j a x φ * S φ ∂arc = if n = 0 then 1 else 0 := by
    have e : ∀ φ, rho j a x φ * S φ = ∑ k ∈ range r,
        w ^ k / k.factorial * (rho j a x φ * ∫ z, zet j a x φ z ^ (n + k) ∂γ) := by
      intro φ
      simp only [hS, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have ik : ∀ k, Integrable (fun φ => rho j a x φ * ∫ z, zet j a x φ z ^ (n + k) ∂γ) arc := by
      intro k
      have := int_ff h (n + k) 0
      simpa only [kk, mul_zero, Complex.exp_zero, mul_one] using this
    simp only [e]
    rw [integral_finsetSum _ fun k _ => (ik k).const_mul _]
    have : ∀ k ∈ range r, ∫ φ, w ^ k / k.factorial * (rho j a x φ * ∫ z, zet j a x φ z ^ (n + k) ∂γ) ∂arc
        = if k = 0 then (if n = 0 then 1 else 0) else 0 := by
      intro k hk
      rw [mem_range] at hk
      rw [integral_const_mul, moments h (n + k) (by omega)]
      by_cases k0 : k = 0
      · subst k0; simp
      · rw [if_neg (by omega), if_neg k0, mul_zero]
    rw [sum_congr rfl this, sum_ite_eq' (range r) 0]
    split_ifs with h0 h1 h1
    · rfl
    · rfl
    · exfalso; rw [mem_range] at h0; omega
    · rfl
  have e : ff j a x n w - (if n = 0 then 1 else 0) = ∫ φ, rho j a x φ * (kk j a x n w φ - S φ) ∂arc := by
    simp only [mul_sub]
    rw [integral_sub (int_ff h n w) iS, vS, ff]
  rw [e]
  have i : Integrable (fun φ => rho j a x φ * (kk j a x n w φ - S φ)) arc := by
    simp only [mul_sub]; exact (int_ff h n w).sub iS
  refine (norm_integral_le_integral_norm _).trans ((int_norm_le h (M := ‖w‖ ^ r * ((n + r).factorial * E))
    (by positivity) rem i).trans ?_)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right fac E0) (pow_nonneg (norm_nonneg w) r)) (P1_pos Δ).le
  refine this.trans (le_of_eq (by ring))

/-- The two bounds used at a vertex, in terms of a small parameter `u`. -/
lemma vertex_bounds (n : ℕ) (w : ℂ) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1) (hu : 4 * C2 Δ * u ^ 2 ≤ 1) :
    ∫ φ, ‖rho j a x φ * kk j a x n w φ‖ ∂arc
        ≤ C3 Δ * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) * (u ^ 3)⁻¹ ∧
      ‖ff j a x n w - (if n = 0 then 1 else 0)‖
        ≤ C3 Δ * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) := by
  have P0 := (P1_pos Δ).le
  have C20 := C2_nonneg Δ
  have e1 : C2 Δ * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 / (4 * u ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖w‖)
    nlinarith
  have q4 : ‖w‖ ^ 2 / (4 * u ^ 2) + ‖w‖ ^ 2 / (4 * u ^ 2) = ‖w‖ ^ 2 / (2 * u ^ 2) := by
    field_simp; ring
  have q0 : 0 ≤ ‖w‖ ^ 2 / (4 * u ^ 2) := by positivity
  constructor
  · refine (int_norm_le h (M := n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2))))
      (by positivity) (fun φ => norm_kk h φ n w) (int_ff h n w)).trans ?_
    have h1 : 1 ≤ u ^ (3 - n) * (u ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_of_le_one u0.le u1 (Nat.sub_le _ _)
    have h2 : Real.exp (C2 Δ * ‖w‖ ^ 2) ≤ Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : P1 Δ * (2 * Real.exp (C2 Δ)) ≤ C3 Δ := by
      unfold C3
      have : 2 ≤ 72 * Real.exp 1 := by
        have := Real.one_le_exp (zero_le_one' ℝ); linarith
      have := mul_le_mul_of_nonneg_right this (mul_nonneg (Real.exp_pos (C2 Δ)).le P0)
      nlinarith
    have := mul_le_mul (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg n.factorial)) h2
      (Real.exp_pos _).le (mul_nonneg (C3_pos Δ).le (Nat.cast_nonneg _))
    refine le_trans (le_of_eq (by ring)) (this.trans ?_)
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C3 Δ * n.factorial * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) by
      have := C3_pos Δ; positivity)
    refine le_trans (le_of_eq (mul_one _).symm) (this.trans (le_of_eq (by ring)))
  · refine (norm_ff_sub h n w).trans ?_
    set k := 3 - n with hk
    have hw : ‖w‖ ^ k ≤ u ^ k * (6 * (Real.exp 1 * Real.exp (‖w‖ ^ 2 / (4 * u ^ 2)))) := by
      set y := ‖w‖ / u with hy
      have y0 : 0 ≤ y := div_nonneg (norm_nonneg _) u0.le
      have e : ‖w‖ = u * y := by rw [hy]; field_simp
      have h1 : y ^ k ≤ k.factorial * Real.exp y := by
        have := Real.pow_div_factorial_le_exp y y0 k
        rw [div_le_iff₀ (by positivity)] at this
        linarith
      have h2 : (k.factorial : ℝ) ≤ 6 := by
        have : k.factorial ≤ Nat.factorial 3 := Nat.factorial_le (by omega)
        exact_mod_cast this
      have h3 : y ≤ 1 + ‖w‖ ^ 2 / (4 * u ^ 2) := by
        have : ‖w‖ ^ 2 / (4 * u ^ 2) = y ^ 2 / 4 := by rw [hy]; field_simp
        rw [this]; nlinarith [sq_nonneg (y - 2)]
      have h4 : Real.exp y ≤ Real.exp 1 * Real.exp (‖w‖ ^ 2 / (4 * u ^ 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 h3
      have h5 := h1.trans (mul_le_mul h2 h4 (Real.exp_pos _).le (by norm_num))
      rw [e, mul_pow, ← e]
      exact mul_le_mul_of_nonneg_left h5 (pow_nonneg u0.le _)
    have h2 : Real.exp (C2 Δ * ‖w‖ ^ 2) ≤ Real.exp (‖w‖ ^ 2 / (4 * u ^ 2)) := Real.exp_le_exp.2 e1
    have := mul_le_mul hw (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos (C2 Δ)).le) zero_le_two)
      (show (0:ℝ) ≤ 6 * n.factorial by positivity)) P0) (by positivity)
      (mul_nonneg (pow_nonneg u0.le _) (by positivity))
    refine this.trans (le_of_eq ?_)
    rw [← q4, Real.exp_add]
    unfold C3
    ring

end

end BoundedDegree.Local.Polymers
