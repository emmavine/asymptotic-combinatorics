module

public import LargeDegrees.Imported.Rep

@[expose] public section

/-!
# Taylor expansion of `Log φ`

`φ(t) = (1 - λ + λ e^{it}) e^{-iλt}`, `Λ = λ(1-λ)`, `v(t) = Log φ(t) + Λt²/2 + i c₃ t³` with `c₃ = Λ(1-2λ)/6`. With
`p = λ e^{it} / (1 - λ + λ e^{it})` and `P = p(1-p)` one has `p' = iP` and `P' = iP(1-2p)`, hence `v'''' = P(1-6P)`
exactly. Integrating four times gives the bounds, for real `|t| ≤ 1`.
-/

namespace LargeDegrees.Generic

open LargeDegrees.Imported BoundedDegree.Local LargeDegrees.Spectral Complex

noncomputable section

/-- `v(t) = Log φ(t) + Λt²/2 + i c₃ t³`. -/
def vlog (l t : ℝ) : ℂ :=
  Complex.log (phi l t) + ((l * (1 - l) * t ^ 2 / 2 : ℝ) : ℂ) + ((l * (1 - l) * (1 - 2 * l) / 6 * t ^ 3 : ℝ) : ℂ) * I

namespace LogPhi

/-- `1 - λ + λ e^{it}`. -/
def den (l t : ℝ) : ℂ := ((1 - l : ℝ) : ℂ) + (l : ℂ) * circ t
/-- The tilted probability. -/
def pt (l t : ℝ) : ℂ := (l : ℂ) * circ t / den l t
/-- The tilted variance. -/
def Pt (l t : ℝ) : ℂ := pt l t * (1 - pt l t)

/-- Integration of a power bound. -/
lemma taylor_step {f f' : ℝ → ℂ} {C : ℝ} {n : ℕ} (hf : ∀ t : ℝ, |t| ≤ 1 → HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hb : ∀ t : ℝ, |t| ≤ 1 → ‖f' t‖ ≤ C * |t| ^ n) (t : ℝ) (ht : |t| ≤ 1) :
    ‖f t‖ ≤ C / (n + 1) * |t| ^ (n + 1) := by
  have key : ∀ g g' : ℝ → ℂ, (∀ t : ℝ, |t| ≤ 1 → HasDerivAt g (g' t) t) → g 0 = 0 →
      (∀ t : ℝ, |t| ≤ 1 → ‖g' t‖ ≤ C * |t| ^ n) → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖g t‖ ≤ C / (n + 1) * t ^ (n + 1) := by
    intro g g' hg hg0 hgb t ht0 ht1
    have hab : ∀ x ∈ Set.Icc (0 : ℝ) 1, |x| ≤ 1 := fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f := g) (f' := g')
      (B := fun x => C / (n + 1) * x ^ (n + 1)) (B' := fun x => C * x ^ n)
      (fun x hx => (hg x (hab x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (hab x (Set.Ico_subset_Icc_self hx))).hasDerivWithinAt)
      (by simp [hg0]) (fun x => ?_) (fun x hx => ?_) ⟨ht0, ht1⟩
    · have := (hasDerivAt_pow (n + 1) x).const_mul (C / (n + 1))
      refine this.congr_deriv ?_
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    · have := hgb x (hab x (Set.Ico_subset_Icc_self hx))
      rwa [abs_of_nonneg hx.1] at this
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    exact key f f' hf h0 hb t h ht
  · rw [abs_of_nonpos h] at ht ⊢
    have := key (fun x => f (-x)) (fun x => -f' (-x)) (fun x hx => by
      have := (hf (-x) (by rwa [abs_neg])).scomp x (hasDerivAt_neg x)
      exact this.congr_deriv (by simp)) (by simpa using h0) (fun x hx => by
      have := hb (-x) (by rwa [abs_neg])
      rwa [abs_neg, ← norm_neg] at this) (-t) (by linarith) ht
    simpa using this

lemma hasDerivAt_circ (t : ℝ) : HasDerivAt circ (I * circ t) t := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ) * I) (1 * I) t := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
  exact h.cexp.congr_deriv (by unfold circ; ring)

variable {l t : ℝ}

section

variable (h0 : 0 < l) (h1 : l < 1) (ht : |t| ≤ 1)

include h0 h1 in
lemma lam_le : 0 < l * (1 - l) ∧ l * (1 - l) ≤ 1 / 4 :=
  ⟨mul_pos h0 (by linarith), by nlinarith [sq_nonneg (2 * l - 1)]⟩

include h0 h1 ht

lemma den_sq : 3 / 4 ≤ ‖den l t‖ ^ 2 := by
  have h := psi_sq l t
  unfold psi at h
  rw [den, h]
  have h2 := Real.one_sub_sq_div_two_le_cos (x := t)
  have h3 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
  obtain ⟨h4, h5⟩ := lam_le h0 h1
  nlinarith

lemma den_ne : den l t ≠ 0 := by
  intro h
  have := den_sq h0 h1 ht
  rw [h, norm_zero] at this
  norm_num at this

lemma one_sub_pt : 1 - pt l t = ((1 - l : ℝ) : ℂ) / den l t := by
  have := den_ne h0 h1 ht
  unfold pt
  field_simp
  unfold den
  ring

lemma norm_Pt_le : ‖Pt l t‖ ≤ 4 / 3 * (l * (1 - l)) := by
  have hd := den_sq h0 h1 ht
  have hl : 0 < 1 - l := by linarith
  rw [Pt, one_sub_pt h0 h1 ht, pt, div_mul_div_comm, norm_div, norm_mul, norm_mul, norm_mul, norm_circ, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg hl.le, ← sq,
    div_le_iff₀ (by linarith)]
  nlinarith [(lam_le h0 h1).1]

lemma norm_one_sub_two_pt_le : ‖1 - 2 * pt l t‖ ≤ 7 / 6 := by
  have hd := den_sq h0 h1 ht
  have hl : 0 < 1 - l := by linarith
  have hne := den_ne h0 h1 ht
  have e : 1 - 2 * pt l t = (((1 - l : ℝ) : ℂ) - (l : ℂ) * circ t) / den l t := by
    unfold pt
    field_simp
    unfold den
    ring
  have hn : ‖((1 - l : ℝ) : ℂ) - (l : ℂ) * circ t‖ ≤ 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_circ, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg hl.le]
    linarith
  have hd' : 6 / 7 ≤ ‖den l t‖ := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg (den l t)]
  rw [e, norm_div, div_le_iff₀ (by linarith)]
  linarith

lemma hasDerivAt_den : HasDerivAt (den l) (I * ((l : ℂ) * circ t)) t := by
  have := ((hasDerivAt_circ t).const_mul (l : ℂ)).const_add ((1 - l : ℝ) : ℂ)
  exact this.congr_deriv (by ring)

lemma hasDerivAt_pt : HasDerivAt (pt l) (I * Pt l t) t := by
  have hne := den_ne h0 h1 ht
  have := ((hasDerivAt_circ t).const_mul (l : ℂ)).div (hasDerivAt_den h0 h1 ht) hne
  refine this.congr_deriv ?_
  unfold Pt pt
  field_simp

lemma hasDerivAt_Pt : HasDerivAt (Pt l) (I * (Pt l t * (1 - 2 * pt l t))) t := by
  have h := hasDerivAt_pt h0 h1 ht
  exact (h.mul (h.const_sub 1)).congr_deriv (by unfold Pt; ring)

/-- The fourth derivative. -/
lemma hasDerivAt_four : HasDerivAt (fun t => Pt l t * (1 - 6 * Pt l t))
    (I * (Pt l t * (1 - 2 * pt l t) * (1 - 12 * Pt l t))) t := by
  have h := hasDerivAt_Pt h0 h1 ht
  exact (h.mul ((h.const_mul 6).const_sub 1)).congr_deriv (by ring)

lemma hasDerivAt_phi : HasDerivAt (phi l) (I * (pt l t - l) * phi l t) t := by
  have hne := den_ne h0 h1 ht
  have hc : HasDerivAt (fun t : ℝ => circ (-(l * t))) (-(l : ℂ) * (I * circ (-(l * t)))) t := by
    have h2 : HasDerivAt (fun t : ℝ => -(l * t)) (-l) t :=
      ((hasDerivAt_id t).const_mul l).neg.congr_deriv (by simp)
    have := (hasDerivAt_circ (-(l * t))).scomp t h2
    simpa [Function.comp_def, Complex.real_smul] using this
  have := (hasDerivAt_den h0 h1 ht).mul hc
  refine this.congr_deriv ?_
  change _ = I * (pt l t - l) * (den l t * circ (-(l * t)))
  unfold pt
  field_simp
  ring

/-- `|φ(t) - 1| ≤ Λt²`. -/
lemma norm_phi_sub_one_le : ‖phi l t - 1‖ ≤ l * (1 - l) * t ^ 2 := by
  have hl : 0 < 1 - l := by linarith
  have hexp : ∀ a : ℝ, |a| ≤ 1 → ‖circ (a * t) - 1 - (a * t : ℝ) * I‖ ≤ a ^ 2 * t ^ 2 := by
    intro a ha
    have hn : ‖((a * t : ℝ) : ℂ) * I‖ = |a * t| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h := Complex.norm_exp_sub_one_sub_id_le (x := ((a * t : ℝ) : ℂ) * I) (by
      rw [hn, abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) ht)
    rw [hn, sq_abs, mul_pow] at h
    exact h
  have e : phi l t - 1 = ((1 - l : ℝ) : ℂ) * (circ (-l * t) - 1 - (-l * t : ℝ) * I)
      + (l : ℂ) * (circ ((1 - l) * t) - 1 - ((1 - l) * t : ℝ) * I) := by
    have h2 : circ ((1 - l) * t) = circ t * circ (-(l * t)) := by rw [← circ_add]; congr 1; ring
    rw [phi, h2, neg_mul]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg hl.le]
  have a1 := mul_le_mul_of_nonneg_left (hexp (-l) (by rw [abs_neg, abs_of_pos h0]; exact h1.le)) hl.le
  have a2 := mul_le_mul_of_nonneg_left (hexp (1 - l) (by rw [abs_of_pos hl]; linarith)) h0.le
  calc _ ≤ _ := add_le_add a1 a2
    _ = _ := by ring

lemma norm_phi_sub_one_lt : ‖phi l t - 1‖ < 1 := by
  refine (norm_phi_sub_one_le h0 h1 ht).trans_lt ?_
  have h3 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
  obtain ⟨h4, h5⟩ := lam_le h0 h1
  nlinarith

lemma phi_mem_slitPlane : phi l t ∈ slitPlane := by
  have := mem_slitPlane_of_norm_lt_one (norm_phi_sub_one_lt h0 h1 ht)
  rwa [add_sub_cancel] at this

end

@[simp] lemma circ_zero' : circ 0 = 1 := by simp [circ]
@[simp] lemma pt_zero (l : ℝ) : pt l 0 = l := by simp [pt, den]
lemma Pt_zero (l : ℝ) : Pt l 0 = ((l * (1 - l) : ℝ) : ℂ) := by simp [Pt]
lemma phi_zero (l : ℝ) : phi l 0 = 1 := by simp [phi]

/-- `v'`. -/
def v1 (l t : ℝ) : ℂ :=
  I * (pt l t - l) + ((l * (1 - l) * t : ℝ) : ℂ) + ((l * (1 - l) * (1 - 2 * l) / 2 * t ^ 2 : ℝ) : ℂ) * I
/-- `v''`. -/
def v2 (l t : ℝ) : ℂ := -Pt l t + ((l * (1 - l) : ℝ) : ℂ) + ((l * (1 - l) * (1 - 2 * l) * t : ℝ) : ℂ) * I
/-- `v'''`. -/
def v3 (l t : ℝ) : ℂ := -(I * (Pt l t * (1 - 2 * pt l t))) + ((l * (1 - l) * (1 - 2 * l) : ℝ) : ℂ) * I

/-- Derivative of a real monomial, as a complex function. -/
lemma hasDerivAt_mono (a : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ((a * t ^ n : ℝ) : ℂ)) ((a * (n * t ^ (n - 1)) : ℝ) : ℂ) t :=
  ((hasDerivAt_pow n t).const_mul a).ofReal_comp

section

variable (h0 : 0 < l) (h1 : l < 1)

include h0 h1

lemma deriv0 (ht : |t| ≤ 1) : HasDerivAt (vlog l) (v1 l t) t := by
  have hs := phi_mem_slitPlane h0 h1 ht
  have a := (hasDerivAt_phi h0 h1 ht).clog_real hs
  rw [mul_div_assoc, div_self (slitPlane_ne_zero hs), mul_one] at a
  have b := (a.add (hasDerivAt_mono (l * (1 - l) / 2) 2 t)).add
    ((hasDerivAt_mono (l * (1 - l) * (1 - 2 * l) / 6) 3 t).mul_const I)
  refine (b.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · unfold v1; push_cast; ring
  · simp only [vlog, Pi.add_apply]; push_cast; ring

lemma deriv1 (ht : |t| ≤ 1) : HasDerivAt (v1 l) (v2 l t) t := by
  have a := ((hasDerivAt_pt h0 h1 ht).sub_const (l : ℂ)).const_mul I
  have b := (a.add (hasDerivAt_mono (l * (1 - l)) 1 t)).add
    ((hasDerivAt_mono (l * (1 - l) * (1 - 2 * l) / 2) 2 t).mul_const I)
  refine (b.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · unfold v2; push_cast; linear_combination (Pt l t) * I_mul_I
  · simp only [v1, Pi.add_apply]; push_cast; ring

lemma deriv2 (ht : |t| ≤ 1) : HasDerivAt (v2 l) (v3 l t) t := by
  have a := (hasDerivAt_Pt h0 h1 ht).neg.add_const (((l * (1 - l) : ℝ) : ℂ))
  have b := a.add ((hasDerivAt_mono (l * (1 - l) * (1 - 2 * l)) 1 t).mul_const I)
  refine (b.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · unfold v3; push_cast; ring
  · simp only [v2, Pi.add_apply, Pi.neg_apply]; push_cast; ring

lemma deriv3 (ht : |t| ≤ 1) : HasDerivAt (v3 l) (Pt l t * (1 - 6 * Pt l t)) t := by
  have hP := hasDerivAt_Pt h0 h1 ht
  have hp := hasDerivAt_pt h0 h1 ht
  have a := ((hP.mul ((hp.const_mul 2).const_sub 1)).const_mul I).neg.add_const
    (((l * (1 - l) * (1 - 2 * l) : ℝ) : ℂ) * I)
  refine a.congr_deriv ?_
  have e : (1 - 2 * pt l t) ^ 2 = 1 - 4 * Pt l t := by unfold Pt; ring
  linear_combination (-(Pt l t * (1 - 2 * pt l t) ^ 2) + 2 * Pt l t ^ 2) * I_mul_I + Pt l t * e

lemma v3_zero : v3 l 0 = 0 := by simp only [v3, Pt_zero, pt_zero]; push_cast; ring
omit h0 h1 in
lemma v2_zero : v2 l 0 = 0 := by simp [v2, Pt_zero]
omit h0 h1 in
lemma v1_zero : v1 l 0 = 0 := by simp [v1]
omit h0 h1 in
lemma v0_zero : vlog l 0 = 0 := by simp [vlog, phi_zero]

lemma four_le (ht : |t| ≤ 1) : ‖Pt l t * (1 - 6 * Pt l t)‖ ≤ 4 * (l * (1 - l)) := by
  have hP := norm_Pt_le h0 h1 ht
  obtain ⟨h4, h5⟩ := lam_le h0 h1
  have h6 : ‖1 - 6 * Pt l t‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    norm_num
    linarith
  rw [norm_mul]
  calc _ ≤ 4 / 3 * (l * (1 - l)) * 3 := mul_le_mul hP h6 (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma five_le (ht : |t| ≤ 1) : ‖I * (Pt l t * (1 - 2 * pt l t) * (1 - 12 * Pt l t))‖ ≤ 8 * (l * (1 - l)) := by
  have hP := norm_Pt_le h0 h1 ht
  have hp := norm_one_sub_two_pt_le h0 h1 ht
  obtain ⟨h4, h5⟩ := lam_le h0 h1
  have h6 : ‖1 - 12 * Pt l t‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    norm_num
    linarith
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
  calc _ ≤ 4 / 3 * (l * (1 - l)) * (7 / 6) * 5 :=
        mul_le_mul (mul_le_mul hP hp (norm_nonneg _) (by positivity)) h6 (norm_nonneg _) (by positivity)
    _ ≤ _ := by linarith

lemma v3_le (ht : |t| ≤ 1) : ‖v3 l t‖ ≤ 4 * (l * (1 - l)) * |t| := by
  have := taylor_step (n := 0) (fun t ht => deriv3 h0 h1 ht) (v3_zero h0 h1)
    (fun t ht => by simpa using four_le h0 h1 ht) t ht
  simpa using this

lemma v2_le (ht : |t| ≤ 1) : ‖v2 l t‖ ≤ 2 * (l * (1 - l)) * |t| ^ 2 := by
  have := taylor_step (n := 1) (fun t ht => deriv2 h0 h1 ht) v2_zero
    (fun t ht => by simpa using v3_le h0 h1 ht) t ht
  convert this using 2
  push_cast; ring

/-- `v'''' - 24 c₄` and its successive primitives. -/
lemma w4_le (ht : |t| ≤ 1) : ‖Pt l t * (1 - 6 * Pt l t) - ((l * (1 - l) * (1 - 6 * (l * (1 - l))) : ℝ) : ℂ)‖
    ≤ 8 * (l * (1 - l)) * |t| := by
  have := taylor_step (n := 0) (f := fun t => Pt l t * (1 - 6 * Pt l t)
      - ((l * (1 - l) * (1 - 6 * (l * (1 - l))) : ℝ) : ℂ))
    (fun t ht => (hasDerivAt_four h0 h1 ht).sub_const _) (by rw [Pt_zero]; push_cast; ring)
    (fun t ht => by simpa using five_le h0 h1 ht) t ht
  simpa using this

end

end LogPhi

open LogPhi

variable {l t : ℝ}

section

variable (h0 : 0 < l) (h1 : l < 1) (ht : |t| ≤ 1)

include h0 h1 ht

theorem norm_phi_sub_one_le : ‖phi l t - 1‖ ≤ l * (1 - l) * t ^ 2 := LogPhi.norm_phi_sub_one_le h0 h1 ht

theorem norm_phi_sub_one_lt_one : ‖phi l t - 1‖ < 1 := norm_phi_sub_one_lt h0 h1 ht

theorem exp_log_phi : Complex.exp (Complex.log (phi l t)) = phi l t :=
  Complex.exp_log (slitPlane_ne_zero (phi_mem_slitPlane h0 h1 ht))

/-- `φ(t) = exp(-Λt²/2 - i c₃ t³ + v(t))`. -/
theorem phi_eq_exp_vlog : phi l t = Complex.exp (((-(l * (1 - l) * t ^ 2 / 2) : ℝ) : ℂ)
    + ((-(l * (1 - l) * (1 - 2 * l) / 6 * t ^ 3) : ℝ) : ℂ) * I + vlog l t) := by
  conv_lhs => rw [← exp_log_phi h0 h1 ht]
  unfold vlog
  congr 1
  push_cast
  ring

theorem hasDerivAt_vlog : HasDerivAt (vlog l) (deriv (vlog l) t) t :=
  (deriv0 h0 h1 ht).differentiableAt.hasDerivAt

/-- `|v'(t)| ≤ (2/3) Λ|t|³`. -/
theorem norm_deriv_vlog_le : ‖deriv (vlog l) t‖ ≤ 2 / 3 * (l * (1 - l)) * |t| ^ 3 := by
  rw [(deriv0 h0 h1 ht).deriv]
  have := taylor_step (n := 2) (fun t ht => deriv1 h0 h1 ht) v1_zero (fun t ht => v2_le h0 h1 ht) t ht
  convert this using 2
  push_cast; ring

/-- `|v(t)| ≤ Λt⁴/6`. -/
theorem norm_vlog_le : ‖vlog l t‖ ≤ 1 / 6 * (l * (1 - l)) * t ^ 4 := by
  have := taylor_step (n := 3) (fun t ht => deriv0 h0 h1 ht) v0_zero
    (fun t ht => by have := norm_deriv_vlog_le h0 h1 ht; rwa [(deriv0 h0 h1 ht).deriv] at this) t ht
  have h4 : |t| ^ (3 + 1) = t ^ 4 := by
    rw [show 3 + 1 = 4 from rfl, ← abs_pow, abs_of_nonneg (by positivity)]
  rw [h4] at this
  convert this using 2
  push_cast; ring

/-- `|v(t) - c₄t⁴| ≤ Λ|t|⁵/15`, `c₄ = Λ(1-6Λ)/24`. -/
theorem norm_vlog_sub_le : ‖vlog l t - ((l * (1 - l) * (1 - 6 * (l * (1 - l))) / 24 * t ^ 4 : ℝ) : ℂ)‖
    ≤ 1 / 15 * (l * (1 - l)) * |t| ^ 5 := by
  set K : ℝ := l * (1 - l) * (1 - 6 * (l * (1 - l))) with hK
  have s3 := fun (t : ℝ) (ht : |t| ≤ 1) => taylor_step (n := 1) (C := 8 * (l * (1 - l)))
    (f := fun t => v3 l t - ((K * t ^ 1 : ℝ) : ℂ))
    (fun t ht => (deriv3 h0 h1 ht).sub (hasDerivAt_mono K 1 t)) (by simp [v3_zero h0 h1])
    (fun t ht => by have := w4_le h0 h1 ht; rw [← hK] at this; simpa using this) t ht
  have s2 := fun (t : ℝ) (ht : |t| ≤ 1) => taylor_step (n := 2)
    (f := fun t => v2 l t - ((K / 2 * t ^ 2 : ℝ) : ℂ))
    (fun t ht => (deriv2 h0 h1 ht).sub (hasDerivAt_mono (K / 2) 2 t)) (by simp [v2_zero])
    (fun t ht => by
      refine le_trans (le_of_eq ?_) (s3 t ht)
      congr 2; push_cast; ring) t ht
  have s1 := fun (t : ℝ) (ht : |t| ≤ 1) => taylor_step (n := 3)
    (f := fun t => v1 l t - ((K / 6 * t ^ 3 : ℝ) : ℂ))
    (fun t ht => (deriv1 h0 h1 ht).sub (hasDerivAt_mono (K / 6) 3 t)) (by simp [v1_zero])
    (fun t ht => by
      refine le_trans (le_of_eq ?_) (s2 t ht)
      congr 2; push_cast; ring) t ht
  have s0 := taylor_step (n := 4)
    (f := fun t => vlog l t - ((K / 24 * t ^ 4 : ℝ) : ℂ))
    (fun t ht => (deriv0 h0 h1 ht).sub (hasDerivAt_mono (K / 24) 4 t)) (by simp [v0_zero])
    (fun t ht => by
      refine le_trans (le_of_eq ?_) (s1 t ht)
      congr 2; push_cast; ring) t ht
  refine s0.trans (le_of_eq ?_)
  push_cast; ring

end

/-- `v` is Lipschitz with constant `(2/3)Λr³` on `[-r, r]`, `r ≤ 1`. -/
theorem norm_vlog_sub_vlog_le (h0 : 0 < l) (h1 : l < 1) {r x y : ℝ} (hr : r ≤ 1) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    ‖vlog l x - vlog l y‖ ≤ 2 / 3 * (l * (1 - l)) * r ^ 3 * |x - y| := by
  have hL := (lam_le h0 h1).1
  have := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le (f := vlog l) (f' := deriv (vlog l))
    (C := 2 / 3 * (l * (1 - l)) * r ^ 3)
    (fun z hz => (hasDerivAt_vlog h0 h1 ((abs_le.2 hz).trans hr)).hasDerivWithinAt)
    (fun z hz => (norm_deriv_vlog_le h0 h1 ((abs_le.2 hz).trans hr)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hz) 3) (by positivity)))
    (abs_le.1 hy) (abs_le.1 hx)
  simpa using this

theorem measurable_vlog (l : ℝ) : Measurable (vlog l) := by
  have h : Measurable (phi l) := by
    have hc : Continuous circ := by unfold circ; fun_prop
    unfold phi; fun_prop
  unfold vlog
  fun_prop

end

end LargeDegrees.Generic
