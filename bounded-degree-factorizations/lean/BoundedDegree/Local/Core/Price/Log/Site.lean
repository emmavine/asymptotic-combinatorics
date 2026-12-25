module

public import BoundedDegree.Local.Polymers.Theorem
public import BoundedDegree.Local.Core.Zones.Bulk

@[expose] public section

/-!
# Vertex functions for a general centred site measure (copy of `Polymers.Vertex`)
-/

namespace BoundedDegree.Local.Core.PLog

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree.Local
open BoundedDegree.Local.Polymers (R0 R0_nonneg Tt Tt_pos int_exp_sq int_exp γ)
open Filter
open scoped Real Classical

noncomputable section

/-- Bound on the site densities (times `2π`). -/
def P1 (Δ : ℕ) : ℝ := 2 * BoundedDegree.Local.Core.KZones.PS Δ * Real.exp (R0 Δ)

def C1 (Δ : ℕ) : ℝ := R0 Δ + P1 Δ * R0 Δ + 1
def K0 (Δ : ℕ) : ℝ := P1 Δ * C1 Δ ^ 2 + 1
def C2 (Δ : ℕ) : ℝ := 2 * (C1 Δ + 2 * K0 Δ ^ 2)
def C3 (Δ : ℕ) : ℝ := 72 * Real.exp 1 * Real.exp (C2 Δ) * P1 Δ
def kap (Δ : ℕ) : ℝ := 1 / (16 * K0 Δ ^ 2 + 16)

lemma P1_pos (Δ : ℕ) : 0 < P1 Δ := by
  have := BoundedDegree.Local.Core.KZones.one_le_PS Δ
  have : 0 < BoundedDegree.Local.Core.KZones.PS Δ := by linarith
  unfold P1; positivity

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

/-- A centred site measure. -/
structure Site (Δ : ℕ) where
  ρ : ℝ → ℂ
  η : ℝ → ℂ
  cρ : Continuous ρ
  cη : Continuous η
  ρle : ∀ φ, ‖ρ φ‖ ≤ P1 Δ / (2 * π)
  ηle : ∀ φ, ‖η φ‖ ≤ C1 Δ
  one : ∫ φ, ρ φ ∂arc = 1
  mean : ∫ φ, ρ φ * η φ ∂arc = 0

variable {Δ : ℕ}

def Site.V (h : Site Δ) : ℂ := ∫ φ, h.ρ φ * h.η φ ^ 2 ∂arc
def Site.sig (h : Site Δ) : ℂ := h.V ^ (((2:ℕ) : ℂ)⁻¹)
def Site.zet (h : Site Δ) (φ z : ℝ) : ℂ := h.η φ + I * h.sig * z

lemma Site.sig_sq (h : Site Δ) : h.sig ^ 2 = h.V := Complex.cpow_nat_inv_pow _ two_ne_zero

lemma Site.int_arc_le (h : Site Δ) {f : ℝ → ℂ} (cf : Continuous f) {M : ℝ} (hM : ∀ φ, ‖f φ‖ ≤ M)
    (M0 : 0 ≤ M) : Integrable (fun φ => h.ρ φ * f φ) arc ∧ ∫ φ, ‖h.ρ φ‖ * ‖f φ‖ ∂arc ≤ P1 Δ * M
      ∧ ‖∫ φ, h.ρ φ * f φ ∂arc‖ ≤ P1 Δ * M := by
  have i : Integrable (fun φ => h.ρ φ * f φ) arc := by
    unfold arc; exact ((h.cρ).mul cf).integrableOn_Ioc
  have i' : Integrable (fun φ => ‖h.ρ φ‖ * ‖f φ‖) arc := by
    simpa only [norm_mul] using i.norm
  have hm : arc.real Set.univ = 2 * π := by
    unfold arc
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
    ring
  have b : ∫ φ, ‖h.ρ φ‖ * ‖f φ‖ ∂arc ≤ P1 Δ * M := by
    refine (integral_mono i' (integrable_const (P1 Δ / (2 * π) * M)) fun φ =>
      mul_le_mul (h.ρle φ) (hM φ) (norm_nonneg _) (div_nonneg (P1_pos Δ).le (by positivity))).trans
      (le_of_eq ?_)
    rw [integral_const, hm, smul_eq_mul]
    have := Real.pi_ne_zero
    field_simp
  refine ⟨i, b, (norm_integral_le_integral_norm _).trans ?_⟩
  simpa only [norm_mul] using b

lemma Site.VV_le (h : Site Δ) : ‖h.V‖ ≤ K0 Δ := by
  have C10 : 0 ≤ C1 Δ := le_trans zero_le_one (C1_ge Δ)
  refine ((h.int_arc_le (f := fun φ => h.η φ ^ 2) ((h.cη).pow 2) (M := C1 Δ ^ 2)
    (fun φ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h.ηle φ) 2)
    (sq_nonneg _)).2.2).trans ?_
  unfold K0; linarith

lemma Site.sig_le (h : Site Δ) : ‖h.sig‖ ≤ K0 Δ := by
  have h1 : ‖h.sig‖ ^ 2 ≤ K0 Δ := by
    rw [← norm_pow, h.sig_sq]; exact h.VV_le
  nlinarith [K0_ge Δ, norm_nonneg (h.sig), sq_nonneg (‖h.sig‖ - K0 Δ)]

variable (h : Site Δ)
include h

def Site.hv (h : Site Δ) (n : ℕ) (w : ℂ) (s : ℝ × ℝ) : ℂ :=
  h.ρ s.1 * (h.zet s.1 s.2 ^ n * cexp (h.zet s.1 s.2 * w))

lemma Site.zet_le (φ z : ℝ) : ‖h.zet φ z‖ ≤ C1 Δ + K0 Δ * |z| := by
  refine (norm_add_le _ _).trans (add_le_add (h.ηle φ) ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.sig_le) (abs_nonneg _)

lemma exp_zet (φ : ℝ) {r : ℝ} (r1 : 1 ≤ r) :
    Integrable (fun z => Real.exp (‖h.zet φ z‖ * r)) γ ∧
      ∫ z, Real.exp (‖h.zet φ z‖ * r) ∂γ ≤ 2 * Real.exp ((C1 Δ + 2 * K0 Δ ^ 2) * r ^ 2) := by
  have C10 : 0 ≤ C1 Δ := le_trans zero_le_one (C1_ge Δ)
  have K00 : 0 ≤ K0 Δ := le_trans zero_le_one (K0_ge Δ)
  have le : ∀ z : ℝ, Real.exp (‖h.zet φ z‖ * r)
      ≤ Real.exp ((C1 Δ + 2 * K0 Δ ^ 2) * r ^ 2) * Real.exp (1 / 8 * z ^ 2) := by
    intro z
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right (h.zet_le φ z) (le_trans zero_le_one r1)
    have h2 : C1 Δ * r ≤ C1 Δ * r ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) C10
    have h3 : K0 Δ * |z| * r ≤ 1 / 8 * z ^ 2 + 2 * K0 Δ ^ 2 * r ^ 2 := by
      nlinarith [sq_nonneg (|z| - 4 * K0 Δ * r), sq_abs z]
    nlinarith
  obtain ⟨i8, b8⟩ := int_exp_sq (c := 1 / 8) (by norm_num)
  have i : Integrable (fun z => Real.exp (‖h.zet φ z‖ * r)) γ := by
    refine (i8.const_mul (Real.exp ((C1 Δ + 2 * K0 Δ ^ 2) * r ^ 2))).mono' ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · exact Continuous.aestronglyMeasurable (by unfold Site.zet; fun_prop)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact le z
  refine ⟨i, (integral_mono i (i8.const_mul _) le).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left b8 (Real.exp_pos _).le).trans (le_of_eq (mul_comm _ _))

def Site.kk (h : Site Δ) (n : ℕ) (w : ℂ) (φ : ℝ) : ℂ := ∫ z, h.zet φ z ^ n * cexp (h.zet φ z * w) ∂γ

def Site.ff (h : Site Δ) (n : ℕ) (w : ℂ) : ℂ := ∫ φ, h.ρ φ * h.kk n w φ ∂arc

lemma pow_exp_bound (φ z : ℝ) (n : ℕ) (w : ℂ) :
    ‖h.zet φ z ^ n‖ * Real.exp (‖h.zet φ z‖ * ‖w‖)
      ≤ n.factorial * Real.exp (‖h.zet φ z‖ * (1 + ‖w‖)) := by
  have h1 : ‖h.zet φ z‖ ^ n ≤ n.factorial * Real.exp ‖h.zet φ z‖ := by
    have := Real.pow_div_factorial_le_exp _ (norm_nonneg (h.zet φ z)) n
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
    Integrable (fun z => h.zet φ z ^ n * cexp (h.zet φ z * w)) γ ∧
    ∫ z, ‖h.zet φ z ^ n‖ * Real.exp (‖h.zet φ z‖ * ‖w‖) ∂γ
      ≤ n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2))) := by
  obtain ⟨i, b⟩ := exp_zet h φ (r := 1 + ‖w‖) (by linarith [norm_nonneg w])
  have le := fun z => pow_exp_bound h φ z n w
  have i' : Integrable (fun z => ‖h.zet φ z ^ n‖ * Real.exp (‖h.zet φ z‖ * ‖w‖)) γ := by
    refine (i.const_mul (n.factorial : ℝ)).mono' (Continuous.aestronglyMeasurable (by unfold Site.zet; fun_prop))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact le z
  refine ⟨i'.mono' (Continuous.aestronglyMeasurable (by unfold Site.zet; fun_prop))
    (Filter.Eventually.of_forall fun z => ?_), ?_⟩
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_)) (norm_nonneg _)
    rw [norm_mul]
  · refine (integral_mono i' (i.const_mul _) le).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (b.trans (mul_le_mul_of_nonneg_left (r_bound h w) zero_le_two)) (Nat.cast_nonneg _)

lemma norm_kk_int (φ : ℝ) (n : ℕ) (w : ℂ) :
    ∫ z, ‖h.zet φ z ^ n * cexp (h.zet φ z * w)‖ ∂γ
      ≤ n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2))) := by
  obtain ⟨i, b⟩ := int_pow_zet h φ n w
  refine le_trans ?_ b
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · obtain ⟨i2, _⟩ := exp_zet h φ (r := 1 + ‖w‖) (by linarith [norm_nonneg w])
    refine (i2.const_mul (n.factorial : ℝ)).mono' (Continuous.aestronglyMeasurable (by unfold Site.zet; fun_prop))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact pow_exp_bound h φ z n w
  · show ‖_‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_)) (norm_nonneg _)
    rw [norm_mul]

lemma cont_kk (n : ℕ) (w : ℂ) : StronglyMeasurable (h.kk n w) := by
  refine StronglyMeasurable.integral_prod_right (f := fun φ z =>
    h.zet φ z ^ n * cexp (h.zet φ z * w)) (Continuous.stronglyMeasurable ?_)
  have := h.cη
  unfold Site.zet Function.uncurry
  fun_prop

lemma norm_kk (φ : ℝ) (n : ℕ) (w : ℂ) :
    ‖h.kk n w φ‖ ≤ n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2))) :=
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
    ∫ φ, h.ρ φ * ∫ z, h.zet φ z ^ m ∂γ ∂arc = if m = 0 then 1 else 0 := by
  obtain ⟨g1, g2⟩ := gauss_moments h
  obtain ⟨i1, i2⟩ := int_z
  have C10 : 0 ≤ C1 Δ := le_trans zero_le_one (C1_ge Δ)
  have eint := h.int_arc_le (h.cη) (h.ηle) C10
  have eint2 := h.int_arc_le (f := fun φ => h.η φ ^ 2) ((h.cη).pow 2) (M := C1 Δ ^ 2)
    (fun φ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h.ηle φ) 2) (sq_nonneg _)
  have rint : Integrable (h.ρ) arc := by unfold arc; exact (h.cρ).integrableOn_Ioc
  have e0 : ∫ φ, h.ρ φ * h.η φ ∂arc = 0 := h.mean
  interval_cases m
  · simp [h.one]
  · have : ∀ φ, ∫ z, h.zet φ z ^ 1 ∂γ = h.η φ := by
      intro φ
      simp only [Site.zet, pow_one]
      rw [integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, g1]
      simp
    simp only [this, e0, one_ne_zero, if_false]
  · have : ∀ φ, ∫ z, h.zet φ z ^ 2 ∂γ = h.η φ ^ 2 - h.V := by
      intro φ
      have e : ∀ z : ℝ, h.zet φ z ^ 2
          = h.η φ ^ 2 + (2 * h.η φ * I * h.sig) * z - h.sig ^ 2 * (z:ℂ) ^ 2 := by
        intro z
        unfold Site.zet
        linear_combination (h.sig ^ 2 * (z:ℂ) ^ 2) * Complex.I_sq
      simp only [e]
      have k1 : Integrable (fun z : ℝ => h.η φ ^ 2 + (2 * h.η φ * I * h.sig) * z) γ :=
        (integrable_const _).add (i1.const_mul _)
      rw [integral_sub k1 (i2.const_mul _), integral_add (integrable_const _) (i1.const_mul _),
        integral_const_mul, integral_const_mul, g1, g2, h.sig_sq]
      simp
    simp only [this, mul_sub, two_ne_zero, if_false]
    rw [integral_sub eint2.1 (rint.mul_const _), integral_mul_const, h.one, one_mul]
    exact sub_self _

lemma int_ff (n : ℕ) (w : ℂ) : Integrable (fun φ => h.ρ φ * h.kk n w φ) arc := by
  refine (integrable_const (P1 Δ / (2 * π) * (n.factorial * (2 * (Real.exp (C2 Δ)
    * Real.exp (C2 Δ * ‖w‖ ^ 2)))))).mono'
    (((h.cρ).stronglyMeasurable.mul (cont_kk h n w)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun φ => ?_)
  rw [norm_mul]
  exact mul_le_mul (h.ρle φ) (norm_kk h φ n w) (norm_nonneg _)
    (div_nonneg (P1_pos Δ).le (by positivity))

lemma int_norm_le {F : ℝ → ℂ} {M : ℝ} (M0 : 0 ≤ M) (hF : ∀ φ, ‖F φ‖ ≤ M)
    (i : Integrable (fun φ => h.ρ φ * F φ) arc) : ∫ φ, ‖h.ρ φ * F φ‖ ∂arc ≤ P1 Δ * M := by
  have hm : arc.real Set.univ = 2 * π := by
    unfold arc
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
    ring
  refine (integral_mono i.norm (integrable_const (P1 Δ / (2 * π) * M)) fun φ => ?_).trans (le_of_eq ?_)
  · show ‖_‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (h.ρle φ) (hF φ) (norm_nonneg _) (div_nonneg (P1_pos Δ).le (by positivity))
  · rw [integral_const, hm, smul_eq_mul]
    have := Real.pi_ne_zero
    field_simp

/-- The vertex functions: `f_n(w) = δ_{n0} + O(w^{3-n})`. -/
lemma norm_ff_sub (n : ℕ) (w : ℂ) :
    ‖h.ff n w - (if n = 0 then 1 else 0)‖
      ≤ ‖w‖ ^ (3 - n) * (P1 Δ * (6 * n.factorial * (2 * (Real.exp (C2 Δ)
          * Real.exp (C2 Δ * ‖w‖ ^ 2))))) := by
  set r := 3 - n with hr
  set E := 2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2)) with hE
  have E0 : 0 ≤ E := by positivity
  set S : ℝ → ℂ := fun φ => ∑ k ∈ range r, w ^ k / k.factorial * ∫ z, h.zet φ z ^ (n + k) ∂γ with hS
  have ip : ∀ φ m, Integrable (fun z => h.zet φ z ^ m) γ := by
    intro φ m
    have := (int_pow_zet h φ m 0).1
    simpa using this
  have rem : ∀ φ, ‖h.kk n w φ - S φ‖ ≤ ‖w‖ ^ r * ((n + r).factorial * E) := by
    intro φ
    have e : h.kk n w φ - S φ = ∫ z, h.zet φ z ^ n * (cexp (h.zet φ z * w)
        - ∑ k ∈ range r, (h.zet φ z * w) ^ k / k.factorial) ∂γ := by
      have s : ∀ z : ℝ, h.zet φ z ^ n * ∑ k ∈ range r, (h.zet φ z * w) ^ k / k.factorial
          = ∑ k ∈ range r, w ^ k / k.factorial * h.zet φ z ^ (n + k) := by
        intro z
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by rw [mul_pow, pow_add]; ring
      have iS : Integrable (fun z => ∑ k ∈ range r, w ^ k / k.factorial * h.zet φ z ^ (n + k)) γ :=
        integrable_finsetSum _ fun k _ => (ip φ _).const_mul _
      simp only [mul_sub, s]
      rw [integral_sub (int_pow_zet h φ n w).1 iS, integral_finsetSum _ fun k _ => (ip φ _).const_mul _]
      simp only [Site.kk, hS, integral_const_mul]
    rw [e]
    have le : ∀ z : ℝ, ‖h.zet φ z ^ n * (cexp (h.zet φ z * w)
        - ∑ k ∈ range r, (h.zet φ z * w) ^ k / k.factorial)‖
        ≤ ‖w‖ ^ r * (‖h.zet φ z ^ (n + r)‖ * Real.exp (‖h.zet φ z‖ * ‖w‖)) := by
      intro z
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (norm_exp_sub_sum_le_norm_mul_exp _ _) (norm_nonneg _)).trans
        (le_of_eq ?_)
      rw [norm_mul, mul_pow, norm_pow, norm_pow, pow_add]
      ring
    have i1 : Integrable (fun z => ‖h.zet φ z ^ (n + r)‖ * Real.exp (‖h.zet φ z‖ * ‖w‖)) γ := by
      obtain ⟨i2, _⟩ := exp_zet h φ (r := 1 + ‖w‖) (by linarith [norm_nonneg w])
      refine (i2.const_mul ((n + r).factorial : ℝ)).mono'
        (Continuous.aestronglyMeasurable (by unfold Site.zet; fun_prop))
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
  have iS : Integrable (fun φ => h.ρ φ * S φ) arc := by
    have : (fun φ => h.ρ φ * S φ) = fun φ => ∑ k ∈ range r,
        w ^ k / k.factorial * (h.ρ φ * h.kk (n + k) 0 φ) := by
      funext φ
      simp only [hS, mul_sum, Site.kk, mul_zero, Complex.exp_zero, mul_one]
      exact sum_congr rfl fun k _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun k _ => (int_ff h _ _).const_mul _
  have vS : ∫ φ, h.ρ φ * S φ ∂arc = if n = 0 then 1 else 0 := by
    have e : ∀ φ, h.ρ φ * S φ = ∑ k ∈ range r,
        w ^ k / k.factorial * (h.ρ φ * ∫ z, h.zet φ z ^ (n + k) ∂γ) := by
      intro φ
      simp only [hS, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have ik : ∀ k, Integrable (fun φ => h.ρ φ * ∫ z, h.zet φ z ^ (n + k) ∂γ) arc := by
      intro k
      have := int_ff h (n + k) 0
      simpa only [Site.kk, mul_zero, Complex.exp_zero, mul_one] using this
    simp only [e]
    rw [integral_finsetSum _ fun k _ => (ik k).const_mul _]
    have : ∀ k ∈ range r, ∫ φ, w ^ k / k.factorial * (h.ρ φ * ∫ z, h.zet φ z ^ (n + k) ∂γ) ∂arc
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
  have e : h.ff n w - (if n = 0 then 1 else 0) = ∫ φ, h.ρ φ * (h.kk n w φ - S φ) ∂arc := by
    simp only [mul_sub]
    rw [integral_sub (int_ff h n w) iS, vS, Site.ff]
  rw [e]
  have i : Integrable (fun φ => h.ρ φ * (h.kk n w φ - S φ)) arc := by
    simp only [mul_sub]; exact (int_ff h n w).sub iS
  refine (norm_integral_le_integral_norm _).trans ((int_norm_le h (M := ‖w‖ ^ r * ((n + r).factorial * E))
    (by positivity) rem i).trans ?_)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right fac E0) (pow_nonneg (norm_nonneg w) r)) (P1_pos Δ).le
  refine this.trans (le_of_eq (by ring))

/-- The two bounds used at a vertex, in terms of a small parameter `u`. -/
lemma vertex_bounds (n : ℕ) (w : ℂ) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1) (hu : 4 * C2 Δ * u ^ 2 ≤ 1) :
    ∫ φ, ‖h.ρ φ * h.kk n w φ‖ ∂arc
        ≤ C3 Δ * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) * (u ^ 3)⁻¹ ∧
      ‖h.ff n w - (if n = 0 then 1 else 0)‖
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


lemma kap_le_one (Δ : ℕ) : kap Δ ≤ 1 := by
  unfold kap
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (K0 Δ)]

lemma Site.hv_int (n : ℕ) (w : ℂ) :
    Integrable (h.hv n w) (arc.prod γ) ∧ (∫ s, h.hv n w s ∂(arc.prod γ)) = h.ff n w ∧
      (∫ s, ‖h.hv n w s‖ ∂(arc.prod γ))
        ≤ P1 Δ * (n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2)))) := by
  set M : ℝ := n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2))) with hM
  have M0 : 0 ≤ M := by positivity
  have cz : Continuous fun s : ℝ × ℝ => h.zet s.1 s.2 := by
    have := (h.cη).comp (continuous_fst (X := ℝ) (Y := ℝ))
    unfold Site.zet
    exact this.add (by fun_prop)
  have cv : Continuous (h.hv n w) :=
    ((h.cρ).comp continuous_fst).mul ((cz.pow n).mul (Complex.continuous_exp.comp
      (cz.mul continuous_const)))
  have inner : ∀ φ, Integrable (fun z => h.hv n w (φ, z)) γ := by
    intro φ
    unfold Site.hv
    exact Integrable.const_mul (int_pow_zet h φ n w).1 (h.ρ φ)
  have nin : ∀ φ, ∫ z, ‖h.hv n w (φ, z)‖ ∂γ ≤ ‖h.ρ φ‖ * M := by
    intro φ
    simp only [Site.hv, norm_mul (h.ρ φ)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_kk_int h φ n w) (norm_nonneg _)
  have rint : Integrable (h.ρ) arc := by unfold arc; exact (h.cρ).integrableOn_Ioc
  have outer : Integrable (fun φ => ∫ z, ‖h.hv n w (φ, z)‖ ∂γ) arc := by
    refine (rint.norm.mul_const M).mono'
      (cv.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
      (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact nin φ
  have i : Integrable (h.hv n w) (arc.prod γ) :=
    (integrable_prod_iff cv.aestronglyMeasurable).2 ⟨Eventually.of_forall inner, outer⟩
  refine ⟨i, ?_, ?_⟩
  · rw [integral_prod _ i]
    unfold Site.ff Site.kk
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp only [Site.hv]
    exact integral_const_mul _ _
  · rw [integral_prod _ i.norm]
    have hm : arc.real Set.univ = 2 * π := by
      unfold arc
      rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
      ring
    refine (integral_mono outer (integrable_const (P1 Δ / (2 * π) * M)) fun φ =>
      (nin φ).trans (mul_le_mul_of_nonneg_right (h.ρle φ) M0)).trans (le_of_eq ?_)
    rw [integral_const, hm, smul_eq_mul]
    have := Real.pi_ne_zero
    field_simp

lemma Site.ff_zero : h.ff 0 0 = 1 := by
  have := moments h 0 (by norm_num)
  unfold Site.ff Site.kk
  simpa using this

/-- The bound attached to a vertex. -/
def Bv (Δ n : ℕ) (w : ℂ) (u : ℝ) : ℝ := C3 Δ * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2))

omit h in
lemma Bv_nonneg (Δ n : ℕ) (w : ℂ) {u : ℝ} (u0 : 0 ≤ u) : 0 ≤ Bv Δ n w u := by
  have := C3_pos Δ
  unfold Bv; positivity

lemma Site.norm_hv_le (n : ℕ) (w : ℂ) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1)
    (hu : 4 * C2 Δ * u ^ 2 ≤ 1) : ∫ s, ‖h.hv n w s‖ ∂(arc.prod γ) ≤ Bv Δ n w u * (u ^ 3)⁻¹ := by
  refine (h.hv_int n w).2.2.trans ?_
  have P0 := (P1_pos Δ).le
  have h1 : 1 ≤ u ^ (3 - n) * (u ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_of_le_one u0.le u1 (Nat.sub_le _ _)
  have h2 : Real.exp (C2 Δ * ‖w‖ ^ 2) ≤ Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖w‖)
    nlinarith [sq_nonneg ‖w‖]
  have h3 : P1 Δ * (2 * Real.exp (C2 Δ)) ≤ C3 Δ := by
    unfold C3
    have : 2 ≤ 72 * Real.exp 1 := by
      have := Real.one_le_exp (zero_le_one' ℝ); linarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (Real.exp_pos (C2 Δ)).le P0)
    nlinarith
  have C30 := (C3_pos Δ).le
  have := mul_le_mul (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg n.factorial)) h2
    (Real.exp_pos _).le (mul_nonneg C30 (Nat.cast_nonneg _))
  refine le_trans (le_of_eq (by ring)) (this.trans ?_)
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C3 Δ * n.factorial * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) by
    positivity)
  refine le_trans (le_of_eq (mul_one _).symm) (this.trans (le_of_eq (by unfold Bv; ring)))

lemma Site.norm_ff_le (n : ℕ) (w : ℂ) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1)
    (hu : 4 * C2 Δ * u ^ 2 ≤ 1) : ‖h.ff n w - (if n = 0 then 1 else 0)‖ ≤ Bv Δ n w u :=
  (vertex_bounds h n w u0 u1 hu).2

end

end BoundedDegree.Local.Core.PLog
