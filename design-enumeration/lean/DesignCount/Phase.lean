module

public import DesignCount.Radial
public import DesignCount.Fourier

@[expose] public section

/-!
# The characteristic function of a Bernoulli variable

Near `0` its logarithm is `-v u² / 2` up to a cubic error proportional to the variance `v`
(`phase_exp`, `cubic_deriv`). On the real line, and near it, it decays like
`exp (-c v ‖x‖²)` where `‖x‖` is the distance to `2 π ℤ` (`phase_upper`).
-/

namespace DesignCount

open Metric Set Filter Topology

noncomputable section

variable {p : ℝ}

theorem phi_zero (p : ℝ) : phi p 0 = 1 := by simp [phi]

theorem phi_differentiable (p : ℝ) : Differentiable ℂ (phi p) := by
  unfold phi; fun_prop

theorem weight_norm (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : ‖(p : ℂ)‖ = p ∧ ‖(1 - p : ℂ)‖ = 1 - p := by
  constructor
  · rw [Complex.norm_real, Real.norm_of_nonneg h₀]
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]

/-- The two exponents. -/
theorem exponent_norm (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : ℂ) :
    ‖Complex.I * ((1 - p) * u)‖ = (1 - p) * ‖u‖ ∧ ‖Complex.I * (-p * u)‖ = p * ‖u‖ := by
  obtain ⟨e₁, e₂⟩ := weight_norm h₀ h₁
  constructor
  · rw [norm_mul, Complex.norm_I, one_mul, norm_mul, e₂]
  · rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_neg, e₁]

theorem phi_sub_one (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖phi p u - 1‖ ≤ p * (1 - p) * ‖u‖ ^ 2 := by
  obtain ⟨e₁, e₂⟩ := weight_norm h₀ h₁
  obtain ⟨n₁, n₂⟩ := exponent_norm h₀ h₁ u
  have hun := norm_nonneg u
  have b₁ := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * ((1 - p) * u))
    (by rw [n₁]; nlinarith)
  have b₂ := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (-p * u))
    (by rw [n₂]; nlinarith)
  rw [n₁] at b₁
  rw [n₂] at b₂
  have e : phi p u - 1 = p * (Complex.exp (Complex.I * ((1 - p) * u)) - 1 -
      Complex.I * ((1 - p) * u)) + (1 - p) * (Complex.exp (Complex.I * (-p * u)) - 1 -
      Complex.I * (-p * u)) := by rw [phi]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, e₁, e₂]
  have c₁ := mul_le_mul_of_nonneg_left b₁ h₀
  have c₂ := mul_le_mul_of_nonneg_left b₂ (sub_nonneg.mpr h₁)
  calc _ ≤ p * ((1 - p) * ‖u‖) ^ 2 + (1 - p) * (p * ‖u‖) ^ 2 := add_le_add c₁ c₂
    _ = _ := by ring

theorem var_le (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]

theorem phi_lower (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {u : ℂ} (hu : ‖u‖ ≤ 1) : 3 / 4 ≤ ‖phi p u‖ := by
  have h := phi_sub_one h₀ h₁ hu
  have h₂ : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  have h₃ := var_le p
  have h₄ : 0 ≤ p * (1 - p) := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have h₅ := norm_sub_norm_le (1 : ℂ) (phi p u)
  rw [norm_sub_rev, norm_one] at h₅
  nlinarith [norm_nonneg u]

theorem phi_ne_zero (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    phi p u ≠ 0 := fun h => by
  have := phi_lower h₀ h₁ (mem_ball_zero_iff.mp hu).le
  rw [h, norm_zero] at this
  norm_num at this

/-- The logarithm of `phi p` without its quadratic part. -/
def cubic (p : ℝ) (u : ℂ) : ℂ := radialLog (phi p) u + p * (1 - p) * u ^ 2 / 2

theorem cubic_zero (p : ℝ) : cubic p 0 = 0 := by simp [cubic, radialLog, radial]

theorem phase_exp (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    phi p u = Complex.exp (-(p * (1 - p) * u ^ 2 / 2) + cubic p u) := by
  have h := exp_radialLog (G := phi p) (phi_differentiable p).differentiableOn
    (fun y hy => phi_ne_zero h₀ h₁ hy) hu
  rw [phi_zero, one_mul] at h
  rw [cubic, neg_add_cancel_comm_assoc]
  exact h

theorem cubic_differentiableOn (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    DifferentiableOn ℂ (cubic p) (ball 0 1) :=
  (radialLog_differentiableOn (phi_differentiable p).differentiableOn
    fun y hy => phi_ne_zero h₀ h₁ hy).add (by fun_prop)

theorem phi_hasDerivAt (p : ℝ) (u : ℂ) : HasDerivAt (phi p)
    (Complex.I * (p * (1 - p)) * (Complex.exp (Complex.I * ((1 - p) * u)) -
      Complex.exp (Complex.I * (-p * u)))) u := by
  have h₁ : HasDerivAt (fun u : ℂ => Complex.I * ((1 - p) * u)) (Complex.I * (1 - p)) u := by
    simpa [mul_assoc] using (hasDerivAt_id u).const_mul (Complex.I * (1 - p : ℂ))
  have h₂ : HasDerivAt (fun u : ℂ => Complex.I * (-p * u)) (Complex.I * -p) u := by
    simpa [mul_assoc] using (hasDerivAt_id u).const_mul (Complex.I * (-p : ℂ))
  refine ((h₁.cexp.const_mul (p : ℂ)).add (h₂.cexp.const_mul (1 - p : ℂ))).congr_deriv ?_
  ring

/-- The derivative of the cubic part is quadratic, with the variance as a factor. -/
theorem cubic_deriv (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ‖deriv (cubic p) u‖ ≤ 2 * (p * (1 - p)) * ‖u‖ ^ 2 := by
  have hu₁ : ‖u‖ ≤ 1 := (mem_ball_zero_iff.mp hu).le
  have hv : 0 ≤ p * (1 - p) := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have hφ := phi_ne_zero h₀ h₁ hu
  have hlow := phi_lower h₀ h₁ hu₁
  obtain ⟨n₁, n₂⟩ := exponent_norm h₀ h₁ u
  have hun := norm_nonneg u
  have b₁ := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * ((1 - p) * u))
    (by rw [n₁]; nlinarith)
  have b₂ := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (-p * u))
    (by rw [n₂]; nlinarith)
  rw [n₁] at b₁
  rw [n₂] at b₂
  set e₁ := Complex.exp (Complex.I * ((1 - p) * u))
  set e₂ := Complex.exp (Complex.I * (-p * u))
  have hL : HasDerivAt (radialLog (phi p)) (deriv (phi p) u / phi p u) u := by
    have hd := (radialLog_differentiableOn (phi_differentiable p).differentiableOn
      fun y hy => phi_ne_zero h₀ h₁ hy).differentiableAt (isOpen_ball.mem_nhds hu)
    have h := fderiv_radialLog (phi_differentiable p).differentiableOn
      (fun y hy => phi_ne_zero h₀ h₁ hy) hu 1
    have h' := hd.hasDerivAt
    rwa [← fderiv_apply_one_eq_deriv, h, fderiv_apply_one_eq_deriv] at h'
  have hq : HasDerivAt (fun u : ℂ => (p : ℂ) * (1 - p) * u ^ 2 / 2) (p * (1 - p) * u) u := by
    have := ((hasDerivAt_pow 2 u).const_mul ((p : ℂ) * (1 - p))).div_const 2
    refine this.congr_deriv ?_
    push_cast; ring
  have hE : ‖e₁ - e₂ - Complex.I * u‖ ≤ ‖u‖ ^ 2 := by
    have e : e₁ - e₂ - Complex.I * u = (e₁ - 1 - Complex.I * ((1 - p) * u)) -
        (e₂ - 1 - Complex.I * (-p * u)) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add b₁ b₂).trans ?_)
    have : (1 - p) ^ 2 + p ^ 2 ≤ 1 := by nlinarith
    calc ((1 - p) * ‖u‖) ^ 2 + (p * ‖u‖) ^ 2 = ((1 - p) ^ 2 + p ^ 2) * ‖u‖ ^ 2 := by ring
      _ ≤ 1 * ‖u‖ ^ 2 := by gcongr
      _ = _ := one_mul _
  have hP := phi_sub_one h₀ h₁ hu₁
  have hvn : ‖(p * (1 - p) : ℂ)‖ = p * (1 - p) := by
    rw [norm_mul, (weight_norm h₀ h₁).1, (weight_norm h₀ h₁).2]
  have key : deriv (cubic p) u = (p * (1 - p) : ℂ) *
      (Complex.I * (e₁ - e₂ - Complex.I * u) + u * (phi p u - 1)) / phi p u := by
    have h := (hL.add hq).deriv
    change deriv (cubic p) u = _ at h
    rw [h, (phi_hasDerivAt p u).deriv, eq_div_iff hφ, add_mul, div_mul_cancel₀ _ hφ]
    have := Complex.I_mul_I
    linear_combination (p * (1 - p) * u : ℂ) * this
  rw [key, norm_div, div_le_iff₀ (by linarith), norm_mul, hvn]
  have hsum : ‖Complex.I * (e₁ - e₂ - Complex.I * u) + u * (phi p u - 1)‖ ≤ 5 / 4 * ‖u‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have h₂ : ‖u‖ * ‖phi p u - 1‖ ≤ 1 * (1 / 4 * ‖u‖ ^ 2) :=
      mul_le_mul hu₁ (hP.trans (mul_le_mul_of_nonneg_right (var_le p) (by positivity)))
        (norm_nonneg _) zero_le_one
    linarith
  have h₂ : 0 ≤ p * (1 - p) * ‖u‖ ^ 2 := by positivity
  calc p * (1 - p) * ‖Complex.I * (e₁ - e₂ - Complex.I * u) + u * (phi p u - 1)‖
      ≤ p * (1 - p) * (5 / 4 * ‖u‖ ^ 2) := by gcongr
    _ ≤ 2 * (p * (1 - p)) * ‖u‖ ^ 2 * (3 / 4) := by nlinarith
    _ ≤ _ := by gcongr

theorem cubic_norm (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ‖cubic p u‖ ≤ 2 * (p * (1 - p)) * ‖u‖ ^ 3 := by
  have hu₁ := mem_ball_zero_iff.mp hu
  have hv : 0 ≤ p * (1 - p) := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have hsub : closedBall (0 : ℂ) ‖u‖ ⊆ ball 0 1 := closedBall_subset_ball hu₁
  have h := (convex_closedBall (0 : ℂ) ‖u‖).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := cubic p) (C := 2 * (p * (1 - p)) * ‖u‖ ^ 2) (x := 0) (y := u)
    (fun y hy => (cubic_differentiableOn h₀ h₁).differentiableAt (isOpen_ball.mem_nhds (hsub hy)))
    (fun y hy => (cubic_deriv h₀ h₁ (hsub hy)).trans (by
      have := mem_closedBall_zero_iff.mp hy
      gcongr)) (mem_closedBall_self (norm_nonneg _)) (by simp)
  rw [cubic_zero, sub_zero, sub_zero] at h
  exact h.trans (le_of_eq (by ring))

/-! ## Away from the origin -/

/-- The distance to the multiples of `2 π`. -/
def turn (x : ℝ) : ℝ := ‖(x : AddCircle (2 * Real.pi))‖

theorem turn_nonneg (x : ℝ) : 0 ≤ turn x := norm_nonneg _

theorem turn_le_abs (x : ℝ) : turn x ≤ |x| := by
  exact QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * Real.pi)) (m := x)

theorem turn_add (x y : ℝ) : turn (x + y) ≤ turn x + turn y := by
  rw [turn, AddCircle.coe_add]; exact norm_add_le _ _

theorem turn_rep (x : ℝ) : ∃ k : ℤ, turn x = |x - k * (2 * Real.pi)| ∧ turn x ≤ Real.pi := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨round ((2 * Real.pi)⁻¹ * x), AddCircle.norm_eq _, ?_⟩
  have := AddCircle.norm_le_half_period (2 * Real.pi) (x := (x : AddCircle (2 * Real.pi))) hp.ne'
  rw [abs_of_pos hp] at this
  rw [turn]; linarith

theorem turn_continuous : Continuous turn :=
  continuous_norm.comp (AddCircle.continuous_mk' _)

theorem one_sub_cos (x : ℝ) : turn x ^ 2 / 5 ≤ 1 - Real.cos x := by
  obtain ⟨k, hk, hk'⟩ := turn_rep x
  have h₁ := Real.cos_le_one_sub_mul_cos_sq (x := x - k * (2 * Real.pi)) (by rwa [← hk])
  rw [Real.cos_sub_int_mul_two_pi, ← sq_abs (x - _), ← hk] at h₁
  have hpi : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith
  have h₂ : 1 / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  nlinarith [sq_nonneg (turn x)]

/-- The modulus near the real line. -/
theorem phase_modulus (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (x : ℝ) {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    ‖phi p (x + δ)‖ ^ 2 ≤
      Real.exp (2 * (p * (1 - p) * δ.im ^ 2) -
        p * (1 - p) / 3 * (1 - Real.cos (x + δ.re))) := by
  have hv : 0 ≤ p * (1 - p) := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have hv4 := var_le p
  set v := p * (1 - p) with hvdef
  set y := δ.im
  set X := x + δ.re with hX
  have hy : |y| ≤ 1 := (Complex.abs_im_le_norm δ).trans hδ
  have hy' := abs_le.mp hy
  set a := p * Real.exp (-((1 - p) * y)) with ha
  set b := (1 - p) * Real.exp (p * y) with hb
  have e₁ : phi p (x + δ) = a * Complex.exp (((1 - p) * X : ℝ) * Complex.I) +
      b * Complex.exp ((-(p * X) : ℝ) * Complex.I) := by
    have hz : (x : ℂ) + δ = X + y * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im δ]
      rw [hX]; push_cast; ring
    rw [phi, hz, ha, hb]
    push_cast
    rw [mul_assoc, ← Complex.exp_add, mul_assoc (1 - p : ℂ) (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    have hI := Complex.I_mul_I
    congr 3
    · linear_combination ((1 - p) * y : ℂ) * hI
    · linear_combination (-(p * y) : ℂ) * hI
  have e₂ : ‖phi p (x + δ)‖ ^ 2 = (a + b) ^ 2 - 2 * (a * b) * (1 - Real.cos X) := by
    rw [e₁, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have c : Real.cos X = Real.cos ((1 - p) * X) * Real.cos (-(p * X)) +
        Real.sin ((1 - p) * X) * Real.sin (-(p * X)) := by
      rw [← Real.cos_sub]; congr 1; ring
    rw [c]
    have s₁ := Real.sin_sq_add_cos_sq ((1 - p) * X)
    have s₂ := Real.sin_sq_add_cos_sq (-(p * X))
    linear_combination a ^ 2 * s₁ + b ^ 2 * s₂
  have hq : ∀ s : ℝ, |s| ≤ 1 → Real.exp s ≤ 1 + s + s ^ 2 := fun s hs => by
    have := Real.abs_exp_sub_one_sub_id_le hs
    linarith [(abs_le.mp this).2]
  have hab : a + b ≤ 1 + v * y ^ 2 := by
    have q₁ := hq (-((1 - p) * y)) (by rw [abs_neg, abs_mul, abs_of_nonneg (by linarith)]; nlinarith [abs_nonneg y])
    have q₂ := hq (p * y) (by rw [abs_mul, abs_of_nonneg h₀]; nlinarith [abs_nonneg y])
    have q₃ := mul_le_mul_of_nonneg_left q₁ h₀
    have q₄ := mul_le_mul_of_nonneg_left q₂ (sub_nonneg.mpr h₁)
    calc a + b ≤ _ := add_le_add q₃ q₄
      _ = _ := by rw [hvdef]; ring
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := mul_nonneg (by linarith) (Real.exp_pos _).le
  have habp : v / 3 ≤ a * b := by
    have e : a * b = v * Real.exp ((2 * p - 1) * y) := by
      rw [ha, hb, mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
    have h : Real.exp (-1) ≤ Real.exp ((2 * p - 1) * y) := by
      refine Real.exp_le_exp.mpr ?_
      have : |(2 * p - 1) * y| ≤ 1 := by
        rw [abs_mul]
        have : |2 * p - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg y, abs_nonneg (2 * p - 1)]
      linarith [(abs_le.mp this).1]
    have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    rw [e]
    nlinarith
  have hcos : 0 ≤ 1 - Real.cos X := by linarith [Real.cos_le_one X]
  have hy2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy
  rw [e₂]
  change _ ≤ Real.exp (2 * (v * y ^ 2) - v / 3 * (1 - Real.cos X))
  set A := 1 + v * y ^ 2
  set D := 2 * v / 3 * (1 - Real.cos X) with hD
  have hD0 : 0 ≤ D := by positivity
  have hA1 : 1 ≤ A := by simp only [A]; nlinarith [mul_nonneg hv (sq_nonneg y)]
  have hA2 : A ^ 2 ≤ 2 := by
    have : A ≤ 5 / 4 := by simp only [A]; nlinarith
    nlinarith
  have s₁ : (a + b) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hab 2
  have s₂ : D ≤ 2 * (a * b) * (1 - Real.cos X) := by
    rw [hD]; exact mul_le_mul_of_nonneg_right (by linarith) hcos
  have s₃ : A ^ 2 - D ≤ A ^ 2 * (1 - D / 2) := by nlinarith
  have s₄ : 1 - D / 2 ≤ Real.exp (-(D / 2)) := by linarith [Real.add_one_le_exp (-(D / 2))]
  have s₅ : A ^ 2 ≤ Real.exp (2 * (v * y ^ 2)) := by
    have := Real.add_one_le_exp (v * y ^ 2)
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by linarith) (by simp only [A]; linarith) 2
  calc _ ≤ A ^ 2 * (1 - D / 2) := by linarith
    _ ≤ A ^ 2 * Real.exp (-(D / 2)) := by gcongr
    _ ≤ Real.exp (2 * (v * y ^ 2)) * Real.exp (-(D / 2)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; rw [hD]; ring

/-- Decay near the real line. -/
theorem phase_upper (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (x : ℝ) {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    ‖phi p (x + δ)‖ ≤ Real.exp (p * (1 - p) * (‖δ‖ ^ 2 - turn x ^ 2 / 60)) := by
  have hv : 0 ≤ p * (1 - p) := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have main := phase_modulus h₀ h₁ x hδ
  set v := p * (1 - p) with hvdef
  set y := δ.im
  set X := x + δ.re with hX
  have hys : δ.re ^ 2 + y ^ 2 = ‖δ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hT := one_sub_cos X
  have hturn : turn x ^ 2 ≤ 2 * turn X ^ 2 + 2 * δ.re ^ 2 := by
    have h₂ : turn x ≤ turn X + |δ.re| := by
      have h := turn_add X (-δ.re)
      rw [hX, add_neg_cancel_right] at h
      exact h.trans (add_le_add_right ((turn_le_abs _).trans (abs_neg _).le) _)
    have h₃ := turn_nonneg x
    have h₄ := sq_abs δ.re
    nlinarith [sq_nonneg (turn X - |δ.re|)]
  have final : ‖phi p (x + δ)‖ ^ 2 ≤ Real.exp (v * (‖δ‖ ^ 2 - turn x ^ 2 / 60)) ^ 2 := by
    refine main.trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    rw [← hys]
    push_cast
    have : 2 * y ^ 2 - 1 / 3 * (1 - Real.cos X) ≤
        2 * (δ.re ^ 2 + y ^ 2 - turn x ^ 2 / 60) := by linarith [sq_nonneg δ.re]
    have := mul_le_mul_of_nonneg_left this hv
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp final

/-- The size near the origin, from below. -/
theorem phase_lower (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    Real.exp (-(p * (1 - p) * ((u ^ 2).re / 2 + 2 * ‖u‖ ^ 3))) ≤ ‖phi p u‖ := by
  rw [phase_exp h₀ h₁ hu, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (cubic_norm h₀ h₁ hu))).1
  have e : (-(p * (1 - p) * u ^ 2 / 2 : ℂ)).re = -(p * (1 - p) * ((u ^ 2).re / 2)) := by
    rw [show (-(p * (1 - p) * u ^ 2 / 2 : ℂ)) = ((-(p * (1 - p)) / 2 : ℝ) : ℂ) * u ^ 2 by
      push_cast; ring, Complex.re_ofReal_mul]
    ring
  rw [Complex.add_re, e]
  linarith

end

end DesignCount
