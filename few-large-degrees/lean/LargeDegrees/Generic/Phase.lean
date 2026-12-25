module

public import LargeDegrees.Generic.Hoeffding

@[expose] public section

/-!
# The characteristic function of a cubic form in independent standard normal variables

`phase_one`: one variable, `|E exp (i φ(g)) - exp (-v/2)| ≤ 680 τ⁴` for `φ(t) = α t³ + β t`, `|α|, |β| ≤ τ`,
`v = E φ(g)²` (the proof gives `620`, see `phase_one_sharp`).

`phase`: `|E exp (i Φ) - exp (-Var Φ / 2)| ≤ √(E Rest²) + E Rest² / 2 + 680 N τ⁴`.
-/

namespace LargeDegrees.Generic

open MeasureTheory ProbabilityTheory Finset LargeDegrees.Constants

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Elementary inequalities -/

lemma cos_le_taylor (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ^ 2 - y ^ 4 / 3 ≤ Real.sin y ^ 2 := by
    intro y hy
    by_cases h : 0 ≤ y - y ^ 3 / 6
    · have h1 := pow_le_pow_left₀ h (Real.sin_ge_sub_cube hy) 2
      nlinarith [sq_nonneg (y ^ 3)]
    · have h2 : 0 < y := by
        rcases hy.eq_or_lt with rfl | h'
        · norm_num at h
        · exact h'
      have h3 : 6 < y ^ 2 := by
        by_contra h4
        push Not at h4 h
        nlinarith
      nlinarith [sq_nonneg (Real.sin y), sq_nonneg y]
  have e : Real.cos x = 1 - 2 * Real.sin (|x| / 2) ^ 2 := by
    rw [← Real.cos_abs, show |x| = 2 * (|x| / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    ring_nf
  have h := key (|x| / 2) (by positivity)
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h4 : |x| ^ 4 = x ^ 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, pow_mul, h2]
  rw [div_pow, div_pow, h2, h4] at h
  rw [e]
  linarith

lemma exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  have h0 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h h0, sq_nonneg (x ^ 2)]

lemma norm_expI (x : ℝ) : ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma norm_expI_sub (x y : ℝ) : ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have e : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)
      = Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, norm_expI, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma norm_prod_sub_prod (s : Finset ι) (z w : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖∏ i ∈ s, z i - ∏ i ∈ s, w i‖ ≤ ∑ i ∈ s, ‖z i - w i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have e : z a * ∏ i ∈ s, z i - w a * ∏ i ∈ s, w i
        = (z a - w a) * ∏ i ∈ s, z i + w a * (∏ i ∈ s, z i - ∏ i ∈ s, w i) := by ring
    have h1 : ‖∏ i ∈ s, z i‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hz i
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) h1
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw a)).trans ih

lemma integrable_expI {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) : Integrable (fun x => Complex.exp (f x * Complex.I)) μ := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => (norm_expI _).le)
  exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).comp_aestronglyMeasurable hf

/-! ### One variable -/

lemma fourth_moment_phi {α β τ : ℝ} (hα : |α| ≤ τ) (hβ : |β| ≤ τ) :
    Integrable (fun x => phi α β x ^ 4) (gaussianReal 0 1) ∧
      ∫ x, phi α β x ^ 4 ∂gaussianReal 0 1 ≤ 14868 * τ ^ 4 := by
  have m4 := Constants.moment_one 2
  have m6 := Constants.moment_one 3
  have m8 := Constants.moment_one 4
  have m10 := Constants.moment_one 5
  have m12 := Constants.moment_one 6
  norm_num [Nat.doubleFactorial] at m4 m6 m8 m10 m12
  have i := integrable_pow_gauss
  have i1 : Integrable (fun x : ℝ => x ^ 12 + 4 * x ^ 10) (gaussianReal 0 1) := (i 12).add ((i 10).const_mul 4)
  have i2 : Integrable (fun x : ℝ => x ^ 12 + 4 * x ^ 10 + 6 * x ^ 8) (gaussianReal 0 1) :=
    i1.add ((i 8).const_mul 6)
  have i3 : Integrable (fun x : ℝ => x ^ 12 + 4 * x ^ 10 + 6 * x ^ 8 + 4 * x ^ 6) (gaussianReal 0 1) :=
    i2.add ((i 6).const_mul 4)
  have i4 : Integrable (fun x : ℝ => x ^ 12 + 4 * x ^ 10 + 6 * x ^ 8 + 4 * x ^ 6 + x ^ 4) (gaussianReal 0 1) :=
    i3.add (i 4)
  have b : ∀ x : ℝ, phi α β x ^ 4 ≤ τ ^ 4 * (x ^ 12 + 4 * x ^ 10 + 6 * x ^ 8 + 4 * x ^ 6 + x ^ 4) := by
    intro x
    have h1 : |α * x ^ 2 + β| ≤ τ * (x ^ 2 + 1) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      nlinarith [mul_le_mul_of_nonneg_right hα (sq_nonneg x)]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 4
    rw [Even.pow_abs (by decide)] at h2
    calc phi α β x ^ 4 = x ^ 4 * (α * x ^ 2 + β) ^ 4 := by rw [phi]; ring
      _ ≤ x ^ 4 * (τ * (x ^ 2 + 1)) ^ 4 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have j : Integrable (fun x => phi α β x ^ 4) (gaussianReal 0 1) := by
    refine (i4.const_mul (τ ^ 4)).mono' (by unfold phi; fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact b x
  refine ⟨j, (integral_mono j (i4.const_mul (τ ^ 4)) b).trans ?_⟩
  rw [integral_const_mul, integral_add i3 (i 4), integral_add i2 ((i 6).const_mul 4),
    integral_add i1 ((i 8).const_mul 6), integral_add (i 12) ((i 10).const_mul 4), integral_const_mul,
    integral_const_mul, integral_const_mul, m4, m6, m8, m10, m12]
  exact le_of_eq (by ring)

lemma integrable_phi_sq (α β : ℝ) : Integrable (fun x => phi α β x ^ 2) (gaussianReal 0 1) := by
  have e : ∀ x : ℝ, phi α β x ^ 2 = α ^ 2 * x ^ 6 + 2 * α * β * x ^ 4 + β ^ 2 * x ^ 2 := fun x => by
    rw [phi]; ring
  simp_rw [e]
  exact (((integrable_pow_gauss 6).const_mul _).add ((integrable_pow_gauss 4).const_mul _)).add
    ((integrable_pow_gauss 2).const_mul _)

/-- The characteristic function of an odd function of a standard normal variable is real. -/
lemma integral_expI_odd {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, f (-x) = -f x) :
    ∫ x, Complex.exp (f x * Complex.I) ∂gaussianReal 0 1 = ((∫ x, Real.cos (f x) ∂gaussianReal 0 1 : ℝ) : ℂ) := by
  have e : ∀ x, Complex.exp (f x * Complex.I)
      = ((Real.cos (f x) : ℝ) : ℂ) + ((Real.sin (f x) : ℝ) : ℂ) * Complex.I := fun x => by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have ic : Integrable (fun x => Real.cos (f x)) (gaussianReal 0 1) :=
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_cos_le_one _)
  have is : Integrable (fun x => Real.sin (f x)) (gaussianReal 0 1) :=
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_sin_le_one _)
  have jc : Integrable (fun x => ((Real.cos (f x) : ℝ) : ℂ)) (gaussianReal 0 1) := ic.ofReal
  have js : Integrable (fun x => ((Real.sin (f x) : ℝ) : ℂ) * Complex.I) (gaussianReal 0 1) :=
    is.ofReal.mul_const _
  have hs : ∫ x, Real.sin (f x) ∂gaussianReal 0 1 = 0 :=
    integral_odd (f := fun x => Real.sin (f x)) fun x => by rw [h, Real.sin_neg]
  simp_rw [e]
  rw [integral_add jc js, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hs]
  simp

lemma phase_one_sharp {α β τ : ℝ} (hα : |α| ≤ τ) (hβ : |β| ≤ τ) :
    ‖∫ x, Complex.exp (phi α β x * Complex.I) ∂gaussianReal 0 1
      - Real.exp (-(∫ x, phi α β x ^ 2 ∂gaussianReal 0 1) / 2)‖ ≤ 620 * τ ^ 4 := by
  have c : Continuous (phi α β) := by unfold phi; fun_prop
  rw [integral_expI_odd c fun x => by simp only [phi]; ring, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  obtain ⟨i4, h4⟩ := fourth_moment_phi hα hβ
  have i2 := integrable_phi_sq α β
  have ic : Integrable (fun x => Real.cos (phi α β x)) (gaussianReal 0 1) :=
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_cos_le_one _)
  have hv := integral_phi_sq α β
  set v := ∫ x, phi α β x ^ 2 ∂gaussianReal 0 1
  set q := ∫ x, phi α β x ^ 4 ∂gaussianReal 0 1
  have t0 : 0 ≤ τ := (abs_nonneg _).trans hα
  have v0 : 0 ≤ v := integral_nonneg fun x => sq_nonneg _
  have v1 : v ≤ 22 * τ ^ 2 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hα
    obtain ⟨b1, b2⟩ := abs_le.1 hβ
    rw [hv]
    nlinarith [mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2), mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1),
      sq_nonneg (α - β), mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a1),
      mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b1)]
  have v2 : v ^ 2 ≤ 484 * τ ^ 4 := by nlinarith [pow_le_pow_left₀ v0 v1 2]
  have one : ∫ _x : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by simp
  have i1 : Integrable (fun x => 1 - phi α β x ^ 2 / 2) (gaussianReal 0 1) := (integrable_const 1).sub (i2.div_const 2)
  have e1 : ∫ x, (1 - phi α β x ^ 2 / 2) ∂gaussianReal 0 1 = 1 - v / 2 := by
    rw [integral_sub (integrable_const 1) (i2.div_const 2), one, integral_div]
  have lo : 1 - v / 2 ≤ ∫ x, Real.cos (phi α β x) ∂gaussianReal 0 1 := by
    rw [← e1]
    exact integral_mono i1 ic fun x => Real.one_sub_sq_div_two_le_cos
  have hi : ∫ x, Real.cos (phi α β x) ∂gaussianReal 0 1 ≤ 1 - v / 2 + q / 24 := by
    refine (integral_mono ic (i1.add (i4.div_const 24)) fun x => cos_le_taylor _).trans (le_of_eq ?_)
    rw [← e1, ← integral_div]
    exact integral_add i1 (i4.div_const 24)
  have elo := Real.add_one_le_exp (-v / 2)
  have ehi := exp_neg_le (x := v / 2) (by positivity)
  rw [show -(v / 2) = -v / 2 by ring] at ehi
  have t4 : 0 ≤ τ ^ 4 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- **One variable.** -/
theorem phase_one {α β τ : ℝ} (hα : |α| ≤ τ) (hβ : |β| ≤ τ) :
    ‖∫ x, Complex.exp (phi α β x * Complex.I) ∂gaussianReal 0 1
      - Real.exp (-(∫ x, phi α β x ^ 2 ∂gaussianReal 0 1) / 2)‖ ≤ 680 * τ ^ 4 :=
  (phase_one_sharp hα hβ).trans (by nlinarith [show 0 ≤ τ ^ 4 by positivity])

/-! ### The phase -/

lemma integral_abs_le_sqrt {f : (ι → ℝ) → ℝ} (h1 : Integrable f (std ι)) (h2 : Integrable (fun g => f g ^ 2) (std ι)) :
    ∫ g, |f g| ∂std ι ≤ √(∫ g, f g ^ 2 ∂std ι) := by
  set m := ∫ g, |f g| ∂std ι
  have h : ∫ g, 2 * m * |f g| ∂std ι ≤ ∫ g, (f g ^ 2 + m ^ 2) ∂std ι := by
    refine integral_mono (h1.abs.const_mul _) (h2.add (integrable_const _)) fun g => ?_
    dsimp only
    nlinarith [sq_nonneg (|f g| - m), sq_abs (f g)]
  rw [integral_const_mul, integral_add h2 (integrable_const _)] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- **The phase**, with the second moment of the cubic form. -/
theorem phase_sq {F : ι → ι → ι → ℝ} (hF : Symm3 F) {τ : ℝ} (hα : ∀ a, |al F a| ≤ τ) (hβ : ∀ a, |be F a| ≤ τ) :
    ‖∫ g, Complex.exp (cubic F g * Complex.I) ∂std ι - Real.exp (-(∫ g, cubic F g ^ 2 ∂std ι) / 2)‖
      ≤ √(∫ g, rest F g ^ 2 ∂std ι) + (∫ g, rest F g ^ 2 ∂std ι) / 2 + 680 * Fintype.card ι * τ ^ 4 := by
  set R := ∫ g, rest F g ^ 2 ∂std ι
  set v : ι → ℝ := fun a => ∫ x, phi (al F a) (be F a) x ^ 2 ∂gaussianReal 0 1
  set S : (ι → ℝ) → ℝ := fun g => ∑ a, phi (al F a) (be F a) (g a)
  have cS : Continuous S := by unfold S phi; fun_prop
  have R0 : 0 ≤ R := integral_nonneg fun g => sq_nonneg _
  have v0 : 0 ≤ ∑ a, v a := sum_nonneg fun a _ => integral_nonneg fun g => sq_nonneg _
  have hV : ∫ g, cubic F g ^ 2 ∂std ι = ∑ a, v a + R := integral_cubic_sq hF
  have s1 : ‖∫ g, Complex.exp (cubic F g * Complex.I) ∂std ι - ∫ g, Complex.exp (S g * Complex.I) ∂std ι‖ ≤ √R := by
    rw [← integral_sub (integrable_expI (integrable_cubic F).aestronglyMeasurable)
      (integrable_expI cS.aestronglyMeasurable)]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun g => norm_nonneg _) (integrable_rest F).abs
        (ae_of_all _ fun g => norm_expI_sub _ _)).trans ?_)
    exact integral_abs_le_sqrt (integrable_rest F) (integrable_rest_sq F)
  have s2 : ∫ g, Complex.exp (S g * Complex.I) ∂std ι
      = ∏ a, ∫ x, Complex.exp (phi (al F a) (be F a) x * Complex.I) ∂gaussianReal 0 1 := by
    rw [std, ← integral_fintype_prod_eq_prod
      (f := fun a (x : ℝ) => Complex.exp (phi (al F a) (be F a) x * Complex.I))]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    dsimp only [S]
    rw [← Complex.exp_sum, Complex.ofReal_sum, sum_mul]
  have s3 : ‖∏ a, ∫ x, Complex.exp (phi (al F a) (be F a) x * Complex.I) ∂gaussianReal 0 1
      - ∏ a, ((Real.exp (-v a / 2) : ℝ) : ℂ)‖ ≤ 680 * Fintype.card ι * τ ^ 4 := by
    refine (norm_prod_sub_prod univ _ _ (fun a => ?_) fun a => ?_).trans ?_
    · refine (norm_integral_le_integral_norm _).trans ?_
      simp_rw [norm_expI]
      simp
    · rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
      have : 0 ≤ v a := integral_nonneg fun g => sq_nonneg _
      linarith
    · refine (sum_le_sum fun a _ => phase_one (hα a) (hβ a)).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
  have s4 : ∏ a, ((Real.exp (-v a / 2) : ℝ) : ℂ) = ((Real.exp (-(∑ a, v a) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← sum_neg_distrib, sum_div]
  have s5 : ‖((Real.exp (-(∑ a, v a) / 2) : ℝ) : ℂ) - ((Real.exp (-(∑ a, v a + R) / 2) : ℝ) : ℂ)‖ ≤ R / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show -(∑ a, v a + R) / 2 = -(∑ a, v a) / 2 + -R / 2 by ring, Real.exp_add]
    have h1 : Real.exp (-(∑ a, v a) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-(∑ a, v a) / 2)
    have h3 := Real.add_one_le_exp (-R / 2)
    have h4 : Real.exp (-R / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  rw [hV]
  rw [s2] at s1
  rw [s4] at s3
  have t := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add s1 s3)) s5)
  linarith

/-- **The phase.** -/
theorem phase {F : ι → ι → ι → ℝ} (hF : Symm3 F) {τ : ℝ} (hα : ∀ a, |al F a| ≤ τ) (hβ : ∀ a, |be F a| ≤ τ) :
    ‖∫ g, Complex.exp (cubic F g * Complex.I) ∂std ι - Real.exp (-Var[cubic F; std ι] / 2)‖
      ≤ √(∫ g, rest F g ^ 2 ∂std ι) + (∫ g, rest F g ^ 2 ∂std ι) / 2 + 680 * Fintype.card ι * τ ^ 4 := by
  rw [variance_cubic hF]
  exact phase_sq hF hα hβ

end

end LargeDegrees.Generic
