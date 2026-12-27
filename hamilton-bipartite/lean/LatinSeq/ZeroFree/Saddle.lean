module

public import OneFactorizations.SaddlePoint.Saddle

@[expose] public section

/-!
# Saddle point for `∫ x^n e^(-nx) g(x) dx`

The case of weight `x^(n-1/2)` is `OneFactorizations.Saddle.integral_ne_zero`; the extra factor `x^(1/2)`
is put into the function `F` near `1`, and into the dominating function on the tail.
-/

namespace LatinSeq.ZeroFree

open Complex Set Filter MeasureTheory Metric OneFactorizations.Saddle
open scoped Topology Real

noncomputable section

def maj' (x : ℝ) : ℝ := (x + 1) * Real.exp (-x)

lemma maj'_integrable : IntegrableOn maj' (Ioi 0) := by
  have h1 := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  have h2 := Real.GammaIntegral_convergent (s := 1) (by norm_num)
  refine IntegrableOn.congr_fun (h1.add h2) (fun x hx => ?_) measurableSet_Ioi
  have hx0 : (0 : ℝ) < x := hx
  simp only [Pi.add_apply, maj']
  norm_num
  ring

lemma tail_le' (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 < x) (h : x ≤ 3 / 4 ∨ 5 / 4 < x) :
    x ^ n * Real.exp (-(n * x)) * (1 + 1 / 1000 / x) ^ n ≤
      4 * Real.exp (-n) * Real.exp (-(n / 125)) * maj' x := by
  have h1 := mul_le_mul_of_nonneg_left (tail_le n hn x hx h)
    (Real.rpow_nonneg hx.le (1 / 2 : ℝ))
  have e1 : x ^ (1 / 2 : ℝ) * x ^ ((n : ℝ) - 1 / 2) = x ^ n := by
    rw [← Real.rpow_add hx, ← Real.rpow_natCast]; congr 1; ring
  have e2 : x ^ (1 / 2 : ℝ) * maj x = maj' x := by
    unfold maj maj'
    have : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ) = 1 := by
      rw [← Real.rpow_add hx]; norm_num
    linear_combination ((x + 1) * Real.exp (-x)) * this
  calc x ^ n * Real.exp (-(n * x)) * (1 + 1 / 1000 / x) ^ n
      = x ^ (1 / 2 : ℝ) * (x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) * (1 + 1 / 1000 / x) ^ n) := by
        rw [← e1]; ring
    _ ≤ x ^ (1 / 2 : ℝ) * (4 * Real.exp (-n) * Real.exp (-(n / 125)) * maj x) := h1
    _ = 4 * Real.exp (-n) * Real.exp (-(n / 125)) * maj' x := by rw [← e2]; ring

/-- **The saddle point.** A function which is `exp F` near `1`, `F = o(n)` holomorphic, and at most
`(1 + 1/(1000x))^n` in size, has a non-zero Gamma integral. -/
theorem integral_ne_zero' : ∀ᶠ n : ℕ in atTop, ∀ (g : ℝ → ℂ) (F : ℂ → ℂ),
    (∀ z ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ F z) →
    (∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖F z‖ ≤ δ / 2 * n) →
    (∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), g x = Complex.exp (F x)) →
    (∀ x : ℝ, 0 < x → ‖g x‖ ≤ Real.exp (δ * n) * (n + 1) * (1 + 1 / 1000 / x) ^ n) →
    IntegrableOn (fun x : ℝ => ((x ^ n * Real.exp (-(n * x)) : ℝ) : ℂ) * g x)
      (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), ((x ^ n * Real.exp (-(n * x)) : ℝ) : ℂ) * g x) ≠ 0 := by
  have hbig : ∀ᶠ n : ℕ in atTop, (2000000 : ℝ) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_gap (4 * ∫ x in Ioi (0 : ℝ), maj' x), eventually_ge_atTop 16, hbig]
    with n hgap hn hbn g F₀ hF₀ hM₀ hg₀ htail hint h0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set F : ℂ → ℂ := fun z => F₀ z + Complex.log z / 2 with hFdef
  have hball : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), z ∈ slitPlane ∧ ‖Complex.log z‖ ≤ 1 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := (Complex.abs_re_le_norm (z - 1)).trans hz
    rw [Complex.sub_re, Complex.one_re, abs_le] at h1
    refine ⟨Or.inl (by linarith [h1.1]), ?_⟩
    have h2 := Complex.norm_log_one_add_half_le_self (z := z - 1) hz
    rw [add_sub_cancel] at h2
    linarith
  have hF : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ F z := fun z hz =>
    (hF₀ z hz).add ((Complex.hasDerivAt_log (hball z hz).1).differentiableAt.div_const 2)
  have hM : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖F z‖ ≤ δ * n := by
    intro z hz
    have h1 := norm_add_le (F₀ z) (Complex.log z / 2)
    rw [norm_div, Complex.norm_two] at h1
    have h2 := hM₀ z hz
    have h3 := (hball z hz).2
    have h4 : (1 : ℝ) ≤ δ / 2 * n := by rw [δ]; linarith
    have h5 : δ / 2 * n + δ / 2 * n = δ * n := by ring
    simp only [hFdef]
    linarith
  have h38 : ball (1 : ℂ) (3 / 8) ⊆ closedBall (1 : ℂ) (1 / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hslit : ∀ z ∈ ball (1 : ℂ) (3 / 8), z ∈ slitPlane := by
    intro z hz
    left
    rw [mem_ball, dist_eq_norm] at hz
    have := (Complex.abs_re_le_norm (z - 1)).trans hz.le
    rw [Complex.sub_re, Complex.one_re, abs_le] at this
    linarith [this.1]
  have hdiff : DifferentiableOn ℂ (hh n F) (ball (1 : ℂ) (3 / 8)) := by
    intro z hz
    have h1 : DifferentiableAt ℂ Complex.log z :=
      (Complex.hasDerivAt_log (hslit z hz)).differentiableAt
    have h2 := hF z (h38 hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold hh
    fun_prop
  obtain ⟨H, hH⟩ := hdiff.isExactOn_ball
  have hc := hdiff.continuousOn
  set I : ℝ → ℂ := fun x => ((x ^ n * Real.exp (-(n * x)) : ℝ) : ℂ) * g x with hI
  have hle : (3 / 4 : ℝ) ≤ 5 / 4 := by norm_num
  -- the real segment
  have hreal : H ((5 / 4 : ℝ) : ℂ) - H ((3 / 4 : ℝ) : ℂ) = ∫ x in (3 / 4 : ℝ)..(5 / 4), I x := by
    have hmem : ∀ s ∈ uIcc (3 / 4 : ℝ) (5 / 4), (0 : ℂ) + (s : ℂ) * 1 ∈ ball (1 : ℂ) (3 / 8) := by
      intro s hs
      rw [uIcc_of_le hle] at hs
      rw [zero_add, mul_one, mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have h1 := segment_eq _ H _ hH hc 0 1 (3 / 4) (5 / 4) hmem
    simp only [zero_add, mul_one] at h1
    rw [h1]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hle] at hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    simp only [hI, hh, hFdef]
    have e : x ^ n = Real.exp (n * Real.log x) := by rw [Real.exp_nat_mul, Real.exp_log hx0]
    rw [hg₀ x hx, e, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.ofReal_log hx0.le]
    congr 1
    push_cast
    ring
  -- the tail
  have hsplit : (∫ x in Ioi (0 : ℝ), I x) =
      (∫ x in (3 / 4 : ℝ)..(5 / 4), I x) + ∫ x in Ioi (0 : ℝ) \ Ioc (3 / 4) (5 / 4), I x := by
    have hsub : Ioc (3 / 4 : ℝ) (5 / 4) ⊆ Ioi 0 := fun x hx =>
      lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hx.1
    rw [intervalIntegral.integral_of_le hle, setIntegral_sdiff measurableSet_Ioc hint hsub]
    ring
  have htl : ‖∫ x in Ioi (0 : ℝ) \ Ioc (3 / 4) (5 / 4), I x‖ ≤
      (4 * ∫ x in Ioi (0 : ℝ), maj' x) * (n + 1) * Real.exp (-(n / 125)) *
        (Real.exp (-n) * Real.exp (δ * n)) := by
    set A : ℝ := Real.exp (δ * n) * (n + 1) * (4 * Real.exp (-n) * Real.exp (-(n / 125))) with hA
    have hA0 : 0 ≤ A := by positivity
    have hmaj : IntegrableOn (fun x => A * maj' x) (Ioi 0) := maj'_integrable.const_mul A
    refine (norm_integral_le_of_norm_le (g := fun x => A * maj' x)
      (hmaj.mono_set sdiff_subset) ?_).trans ?_
    · refine (ae_restrict_iff' (measurableSet_Ioi.diff measurableSet_Ioc)).2
        (Eventually.of_forall fun x hx => ?_)
      have hx0 : (0 : ℝ) < x := hx.1
      have hx' : x ≤ 3 / 4 ∨ 5 / 4 < x := by
        rcases le_or_gt x (3 / 4) with h | h
        · exact Or.inl h
        · exact Or.inr (not_le.1 fun h' => hx.2 ⟨h, h'⟩)
      have hw0 : 0 ≤ x ^ n * Real.exp (-(n * x)) := by positivity
      simp only [hI]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
      refine (mul_le_mul_of_nonneg_left (htail x hx0) hw0).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (tail_le' n (by omega) x hx0 hx')
        (show 0 ≤ Real.exp (δ * n) * (n + 1) by positivity)
      rw [hA]
      linear_combination h1
    · have hm0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ A * maj' x := by
        intro x hx
        have hx0 : (0 : ℝ) < x := hx
        unfold maj'
        positivity
      refine (setIntegral_mono_set hmaj ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall hm0)) (ae_of_all _ fun _ => And.left)).trans_eq ?_
      rw [integral_const_mul, hA]
      ring
  -- assembly
  obtain ⟨x, hx, hlow⟩ := central n hn F H hH hc hF hM
  have h5 := connector n F H hH hc hM x hx (5 / 4) (Or.inr rfl)
  have h3 := connector n F H hH hc hM x hx (3 / 4) (Or.inl rfl)
  have hrel : H ((5 / 4 : ℝ) * x) - H ((3 / 4 : ℝ) * x) =
      (H ((5 / 4 : ℝ) * x) - H ((5 / 4 : ℝ) : ℂ)) - (H ((3 / 4 : ℝ) * x) - H ((3 / 4 : ℝ) : ℂ)) -
        ∫ x in Ioi (0 : ℝ) \ Ioc (3 / 4) (5 / 4), I x := by
    have h6 : (∫ x in Ioi (0 : ℝ), I x) = 0 := h0
    rw [hsplit, ← hreal] at h6
    linear_combination h6
  rw [hrel] at hlow
  have htri := hlow.trans ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
  have hfin := htri.trans (add_le_add (add_le_add h5 h3) htl)
  have hC0 : 0 ≤ 4 * ∫ x in Ioi (0 : ℝ), maj' x := by
    refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    unfold maj'
    positivity
  set C : ℝ := 4 * ∫ x in Ioi (0 : ℝ), maj' x with hC
  have hdn : Real.exp (-(n / 125)) * Real.exp (δ * n) ≤ Real.exp (-(n / 140)) := by
    rw [← Real.exp_add, Real.exp_le_exp, δ]
    have : (0 : ℝ) ≤ n := hn0.le
    linarith
  have htail2 : C * (n + 1) * Real.exp (-(n / 125)) * (Real.exp (-n) * Real.exp (δ * n)) ≤
      Real.exp (-n) * (C * (n + 1) * Real.exp (-(n / 140))) := by
    have h1 := mul_le_mul_of_nonneg_left hdn
      (show 0 ≤ Real.exp (-(n : ℝ)) * (C * (n + 1)) by positivity)
    linear_combination h1
  have hgap' := mul_lt_mul_of_pos_left hgap (Real.exp_pos (-(n : ℝ)))
  have h9 := hfin.trans (add_le_add le_rfl htail2)
  refine absurd hgap' (not_lt.2 ?_)
  linear_combination h9

end

end LatinSeq.ZeroFree
