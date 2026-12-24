module

public import TwoFactorizations.ZeroDisc
public import OneFactorizations.SaddlePoint.Saddle

/-!
# `saddleStep : SaddleStep`

`integral_ne_zero_tail` is `OneFactorizations.Saddle.integral_ne_zero` with the bound on `g` replaced by a bound
on the whole integrand away from `1`.
-/

@[expose] public section

namespace TwoFactorizations

open Complex Set Filter MeasureTheory Metric OneFactorizations.Saddle
open scoped Topology Real Nat

noncomputable section

theorem integral_ne_zero_tail : ∀ᶠ n : ℕ in atTop, ∀ (g : ℝ → ℂ) (F : ℂ → ℂ),
    (∀ z ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ F z) →
    (∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖F z‖ ≤ δ * n) →
    (∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), g x = Complex.exp (F x)) →
    (∀ x : ℝ, 0 < x → (x ≤ 3 / 4 ∨ 5 / 4 < x) →
      x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) * ‖g x‖ ≤
        Real.exp (δ * n) * (n + 1) * (4 * Real.exp (-n) * Real.exp (-(n / 125))) * maj x) →
    IntegrableOn (fun x : ℝ => ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) * g x)
      (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) * g x) ≠ 0 := by
  filter_upwards [eventually_gap (4 * ∫ x in Ioi (0 : ℝ), maj x), eventually_ge_atTop 16]
    with n hgap hn g F hF hM hg htail hint h0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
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
  set I : ℝ → ℂ := fun x => ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) * g x with hI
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
    simp only [hI, hh]
    rw [hg x hx, Real.rpow_def_of_pos hx0, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add,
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
      (4 * ∫ x in Ioi (0 : ℝ), maj x) * (n + 1) * Real.exp (-(n / 125)) *
        (Real.exp (-n) * Real.exp (δ * n)) := by
    set A : ℝ := Real.exp (δ * n) * (n + 1) * (4 * Real.exp (-n) * Real.exp (-(n / 125))) with hA
    have hA0 : 0 ≤ A := by positivity
    have hmaj : IntegrableOn (fun x => A * maj x) (Ioi 0) := maj_integrable.const_mul A
    refine (norm_integral_le_of_norm_le (g := fun x => A * maj x)
      (hmaj.mono_set sdiff_subset) ?_).trans ?_
    · refine (ae_restrict_iff' (measurableSet_Ioi.diff measurableSet_Ioc)).2
        (Eventually.of_forall fun x hx => ?_)
      have hx0 : (0 : ℝ) < x := hx.1
      have hx' : x ≤ 3 / 4 ∨ 5 / 4 < x := by
        rcases le_or_gt x (3 / 4) with h | h
        · exact Or.inl h
        · exact Or.inr (not_le.1 fun h' => hx.2 ⟨h, h'⟩)
      have hw0 : 0 ≤ x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) := by positivity
      simp only [hI]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
      exact htail x hx0 hx'
    · have hm0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ A * maj x := by
        intro x hx
        have hx0 : (0 : ℝ) < x := hx
        unfold maj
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
  have hC0 : 0 ≤ 4 * ∫ x in Ioi (0 : ℝ), maj x := by
    refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    unfold maj
    positivity
  set C : ℝ := 4 * ∫ x in Ioi (0 : ℝ), maj x with hC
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

/-- The Gamma moments: `gaussMoment` is an integral. -/
lemma moment_integral (Q : Polynomial ℂ) {N : ℕ} (hN : 0 < N) :
    let f : ℝ → ℂ := fun y => ((y ^ (-(1 / 2) : ℝ) * Real.exp (-(N * y)) : ℝ) : ℂ) * Q.eval (2 * N * y : ℂ)
    IntegrableOn f (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), f y = ((Real.sqrt π / Real.sqrt N : ℝ) : ℂ) * gaussMoment Q := by
  intro f
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set term : ℕ → ℝ → ℂ := fun k y =>
    Q.coeff k * (2 * N : ℂ) ^ k * ((y ^ ((k : ℝ) - 1 / 2) * Real.exp (-(N * y)) : ℝ) : ℂ) with hterm
  have hf : ∀ y ∈ Ioi (0 : ℝ), f y = ∑ k ∈ Q.support, term k y := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    simp only [f, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : y ^ ((k : ℝ) - 1 / 2) = y ^ (-(1 / 2) : ℝ) * y ^ k := by
      rw [show (k : ℝ) - 1 / 2 = -(1 / 2) + k by ring, Real.rpow_add hy0, Real.rpow_natCast]
    simp only [hterm, e, mul_pow]
    push_cast
    ring
  have hint : ∀ k : ℕ, IntegrableOn (fun y : ℝ => y ^ ((k : ℝ) - 1 / 2) * Real.exp (-(N * y))) (Ioi 0) := by
    intro k
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ) - 1 / 2) (p := 1) (b := N)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) one_pos hN0
    refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one, neg_mul]
  have hintt : ∀ k ∈ Q.support, IntegrableOn (term k) (Ioi 0) := fun k _ =>
    (Integrable.ofReal (hint k)).const_mul _
  have hsum : IntegrableOn (fun y => ∑ k ∈ Q.support, term k y) (Ioi 0) := integrable_finsetSum _ hintt
  refine ⟨hsum.congr_fun (fun y hy => (hf y hy).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hf, integral_finsetSum _ hintt]
  unfold gaussMoment
  rw [Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hI : ∫ y in Ioi (0 : ℝ), y ^ ((k : ℝ) - 1 / 2) * Real.exp (-(N * y)) =
      ((2 * k - 1 : ℕ)‼ : ℝ) * Real.sqrt π / (2 ^ k * (N : ℝ) ^ k * Real.sqrt N) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1 / 2) (r := N) (by positivity) hN0
    have e : (k : ℝ) + 1 / 2 - 1 = (k : ℝ) - 1 / 2 := by ring
    rw [e] at h
    rw [h, Real.Gamma_nat_add_half]
    have e2 : (1 / (N : ℝ)) ^ ((k : ℝ) + 1 / 2) = 1 / ((N : ℝ) ^ k * Real.sqrt N) := by
      rw [Real.div_rpow zero_le_one hN0.le, Real.one_rpow, Real.rpow_add hN0, Real.rpow_natCast,
        Real.sqrt_eq_rpow]
    rw [e2]
    field_simp
  simp only [hterm]
  rw [integral_const_mul, integral_complex_ofReal, hI]
  have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have hNc : (N : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN.ne')
  have hs : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hN0).ne'
  push_cast
  rw [mul_pow]
  field_simp

theorem saddleStep : SaddleStep := by
  have hδ0 : (0 : ℝ) < δ := by norm_num [δ]
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [integral_ne_zero_tail, eventually_ge_atTop 4000000] with N hmain hN Q F h hzero
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (4000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  set g : ℝ → ℂ := fun y => Q.eval (2 * N * y : ℂ) / ((N : ℂ) * y) ^ N with hg
  set F' : ℂ → ℂ := fun z => F (2 * N * z) + N * Complex.log (1 - (2 * N * z)⁻¹) with hF'
  have hnorm : ∀ z : ℂ, ‖(2 * N * z : ℂ)‖ = 2 * N * ‖z‖ := fun z => by
    rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_natCast]
  have hz : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), (N : ℝ) / 2 ≤ ‖(2 * N * z : ℂ)‖ ∧
      ‖(2 * N * z : ℂ)⁻¹‖ ≤ 1 / N := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : 1 / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at this
      linarith
    have h2 : (N : ℝ) ≤ ‖(2 * N * z : ℂ)‖ := by
      rw [hnorm]
      nlinarith
    refine ⟨by linarith, ?_⟩
    rw [norm_inv, one_div]
    exact inv_anti₀ hN0 h2
  have hsmall : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖-(2 * N * z : ℂ)⁻¹‖ ≤ 1 / 2 := by
    intro z h'
    rw [norm_neg]
    exact (hz z h').2.trans (by rw [div_le_div_iff₀ hN0 two_pos]; linarith)
  have hF'd : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ F' z := by
    intro z h'
    have hz0 : (2 * N * z : ℂ) ≠ 0 := by
      intro h0
      have := (hz z h').1
      rw [h0, norm_zero] at this
      linarith
    have h1 : DifferentiableAt ℂ (fun z : ℂ => 2 * N * z) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun z => F (2 * N * z)) z :=
      DifferentiableAt.comp (f := fun z : ℂ => 2 * N * z) z (h _ (hz z h').1).1 h1
    have h3 : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 * N * z)⁻¹) z :=
      (differentiableAt_const _).sub (h1.inv hz0)
    have h4 : (1 - (2 * N * z)⁻¹ : ℂ) ∈ slitPlane := by
      rw [sub_eq_add_neg]
      exact Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt (hsmall z h') (by norm_num))
    exact h2.add ((h3.clog h4).const_mul _)
  have hF'n : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖F' z‖ ≤ δ * N := by
    intro z h'
    have h1 := (h _ (hz z h').1).2.2
    have h2 := Complex.norm_log_one_add_half_le_self (hsmall z h')
    rw [← sub_eq_add_neg, norm_neg] at h2
    have h3 : ‖(N : ℂ) * Complex.log (1 - (2 * N * z)⁻¹)‖ ≤ 3 / 2 := by
      rw [norm_mul, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (hz z h').2 (by norm_num)))
        hN0.le).trans_eq ?_
      field_simp
    refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
    unfold δ
    linarith
  have hQ : ∀ y : ℝ, 1 / 4 ≤ y → (N : ℝ) / 2 ≤ ‖(2 * N * y : ℂ)‖ := by
    intro y hy
    rw [hnorm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hgF : ∀ y ∈ Icc (3 / 4 : ℝ) (5 / 4), g y = Complex.exp (F' y) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by linarith [hy.1]
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have hmem : (y : ℂ) ∈ closedBall (1 : ℂ) (1 / 2) := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have h1 := (h _ (hQ y (by linarith [hy.1]))).2.1
    have hne : (1 - (2 * N * y : ℂ)⁻¹) ≠ 0 := by
      intro h0
      have h2 := hsmall _ hmem
      rw [sub_eq_zero] at h0
      rw [norm_neg, ← h0, norm_one] at h2
      norm_num at h2
    have e : ((2 * N * y - 1) / 2 : ℂ) = (N * y) * (1 - (2 * N * y)⁻¹) := by
      push_cast
      field_simp
    simp only [hg, hF']
    rw [h1, e, mul_pow, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hne]
    have h3 : ((N : ℂ) * y) ^ N ≠ 0 := pow_ne_zero _ (mul_ne_zero hNc hyc)
    rw [mul_assoc, mul_div_cancel_left₀ _ h3]
    push_cast
    ring
  have htail : ∀ y : ℝ, 0 < y → (y ≤ 3 / 4 ∨ 5 / 4 < y) →
      y ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N * y)) * ‖g y‖ ≤
        Real.exp (δ * N) * (N + 1) * (4 * Real.exp (-N) * Real.exp (-(N / 125))) * maj y := by
    intro y hy0 hy
    have hgn : ‖g y‖ = ‖Q.eval (2 * N * y : ℂ)‖ / ((N : ℝ) * y) ^ N := by
      simp only [hg]
      rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    have hNy : (0 : ℝ) < ((N : ℝ) * y) ^ N := pow_pos (mul_pos hN0 hy0) _
    have hmaj0 : 0 ≤ maj y := by unfold maj; positivity
    rcases le_or_gt (1 / 4 : ℝ) y with h4 | h4
    · have h1 := h _ (hQ y h4)
      have hb : ‖g y‖ ≤ Real.exp (δ * N) * (1 + 1 / 1000 / y) ^ N := by
        rw [hgn, div_le_iff₀ hNy, h1.2.1, norm_mul, norm_pow, Complex.norm_exp]
        have h2 : ‖((2 * N * y - 1) / 2 : ℂ)‖ ≤ N * y * (1 + 1 / 1000 / y) := by
          rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
          have h3 := norm_sub_le (2 * N * y : ℂ) 1
          rw [norm_one, hnorm, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h3
          have e : (N : ℝ) * y * (1 + 1 / 1000 / y) * 2 = 2 * N * y + N / 500 := by
            field_simp; ring
          rw [e]
          linarith
        have h5 : (F (2 * N * y)).re ≤ δ * N := by
          refine (Complex.re_le_norm _).trans (h1.2.2.trans ?_)
          have := mul_nonneg hδ0.le hN0.le
          linarith
        refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 N) (Real.exp_le_exp.2 h5)
          (Real.exp_nonneg _) (by positivity)).trans_eq ?_
        rw [mul_pow]
        ring
      have hw0 : 0 ≤ y ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N * y)) := by positivity
      refine (mul_le_mul_of_nonneg_left hb hw0).trans ?_
      have h6 := mul_le_mul_of_nonneg_left (tail_le N (by omega) y hy0 hy)
        (show 0 ≤ Real.exp (δ * N) by positivity)
      have h7 : 0 ≤ Real.exp (δ * N) * (4 * Real.exp (-N) * Real.exp (-(N / 125)) * maj y) := by positivity
      have h8 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ N + 1 by linarith) h7
      linear_combination h6 + h8
    · -- the maximum modulus principle
      have hmax : ‖Q.eval (2 * N * y : ℂ)‖ ≤ ((N : ℝ) / 4 + 1 / 2) ^ N * Real.exp (δ * N) := by
        have hr : (N : ℝ) / 2 ≠ 0 := by positivity
        refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (N / 2))
          (f := fun z => Q.eval z) isBounded_ball Q.differentiable.diffContOnCl (fun z hz' => ?_) ?_
        · rw [frontier_ball _ hr, mem_sphere_zero_iff_norm] at hz'
          have h1 := h z hz'.ge
          rw [h1.2.1, norm_mul, norm_pow, Complex.norm_exp]
          have h2 : ‖(z - 1) / 2‖ ≤ (N : ℝ) / 4 + 1 / 2 := by
            rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
            have := norm_sub_le z 1
            rw [norm_one, hz'] at this
            linarith
          have h5 : (F z).re ≤ δ * N := by
            refine (Complex.re_le_norm _).trans (h1.2.2.trans ?_)
            have := mul_nonneg hδ0.le hN0.le
            linarith
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 N) (Real.exp_le_exp.2 h5)
            (Real.exp_nonneg _) (by positivity)
        · refine subset_closure ?_
          rw [mem_ball_zero_iff, hnorm, Complex.norm_real, Real.norm_of_nonneg hy0.le]
          nlinarith
      have hq : ((1 : ℝ) / 4 + 1 / (2 * N)) ^ N ≤ 4 * Real.exp (-N) * Real.exp (-(N / 125)) * Real.exp (-(1 / 4)) := by
        have h1 : (1 : ℝ) / 4 + 1 / (2 * N) ≤ Real.exp (-(11 / 10)) := by
          have h2 : Real.exp (11 / 10) ≤ 10 / 3 := by
            rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num, Real.exp_add]
            have h5 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 10) (by norm_num) (by norm_num)
            have h6 := mul_le_mul Real.exp_one_lt_three.le h5 (Real.exp_nonneg _) (by norm_num)
            norm_num at h6 ⊢
            linarith
          have h3 : (3 : ℝ) / 10 ≤ Real.exp (-(11 / 10)) := by
            rw [Real.exp_neg, show (3 : ℝ) / 10 = (10 / 3)⁻¹ by norm_num]
            exact inv_anti₀ (Real.exp_pos _) h2
          have h4 : (1 : ℝ) / (2 * N) ≤ 1 / 20 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        refine (pow_le_pow_left₀ (by positivity) h1 N).trans ?_
        have h4 : (1 : ℝ) ≤ 4 := by norm_num
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (Real.exp_nonneg _) h4) (Real.exp_nonneg _)) (Real.exp_nonneg _))
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith
      have e1 : y ^ ((N : ℝ) - 1 / 2) = y ^ (-(1 / 2) : ℝ) * y ^ N := by
        rw [show (N : ℝ) - 1 / 2 = -(1 / 2) + N by ring, Real.rpow_add hy0, Real.rpow_natCast]
      have e2 : y ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N * y)) * ‖g y‖ =
          y ^ (-(1 / 2) : ℝ) * Real.exp (-(N * y)) * (‖Q.eval (2 * N * y : ℂ)‖ / (N : ℝ) ^ N) := by
        rw [hgn, e1, mul_pow]
        have := (pow_pos hy0 N).ne'
        have := (pow_pos hN0 N).ne'
        field_simp
      have h5 : ‖Q.eval (2 * N * y : ℂ)‖ / (N : ℝ) ^ N ≤ Real.exp (δ * N) *
          (4 * Real.exp (-N) * Real.exp (-(N / 125)) * Real.exp (-(1 / 4))) := by
        rw [div_le_iff₀ (pow_pos hN0 N)]
        have e3 : ((N : ℝ) / 4 + 1 / 2) ^ N = (1 / 4 + 1 / (2 * N)) ^ N * (N : ℝ) ^ N := by
          rw [← mul_pow]; congr 1; field_simp
        rw [e3] at hmax
        refine hmax.trans ?_
        have := mul_le_mul_of_nonneg_right hq (show 0 ≤ (N : ℝ) ^ N * Real.exp (δ * N) by positivity)
        linear_combination this
      have h6 : y ^ (-(1 / 2) : ℝ) * Real.exp (-(N * y)) * Real.exp (-(1 / 4)) ≤ maj y := by
        unfold maj
        have h7 : Real.exp (-(N * y)) ≤ 1 := by
          rw [← Real.exp_zero, Real.exp_le_exp]
          have := mul_nonneg hN0.le hy0.le
          linarith
        have h8 : Real.exp (-(1 / 4)) ≤ (y + 1) * Real.exp (-y) := by
          have h9 : Real.exp (-(1 / 4)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
          exact h9.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith))
        have h10 := mul_le_mul h7 h8 (Real.exp_nonneg _) zero_le_one
        rw [one_mul] at h10
        have h11 := mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg hy0.le (-(1 / 2) : ℝ))
        linear_combination h11
      rw [e2]
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
      have h12 := mul_le_mul_of_nonneg_left h6
        (show 0 ≤ Real.exp (δ * N) * (4 * Real.exp (-N) * Real.exp (-(N / 125))) by positivity)
      have h13 : 0 ≤ Real.exp (δ * N) * (4 * Real.exp (-N) * Real.exp (-(N / 125))) * maj y := by positivity
      have h14 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ N + 1 by linarith) h13
      linear_combination h12 + h14
  -- the integral
  have hmom := moment_integral Q (show 0 < N by omega)
  dsimp only at hmom
  have heq : ∀ y ∈ Ioi (0 : ℝ), ((y ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N * y)) : ℝ) : ℂ) * g y =
      ((N : ℂ) ^ N)⁻¹ * (((y ^ (-(1 / 2) : ℝ) * Real.exp (-(N * y)) : ℝ) : ℂ) * Q.eval (2 * N * y : ℂ)) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have e1 : y ^ ((N : ℝ) - 1 / 2) = y ^ (-(1 / 2) : ℝ) * y ^ N := by
      rw [show (N : ℝ) - 1 / 2 = -(1 / 2) + N by ring, Real.rpow_add hy0, Real.rpow_natCast]
    simp only [hg, e1]
    push_cast
    rw [mul_pow]
    have := pow_ne_zero N hyc
    have := pow_ne_zero N hNc
    field_simp
  refine hmain g F' hF'd hF'n hgF htail ?_ ?_
  · exact IntegrableOn.congr_fun (hmom.1.const_mul _) (fun y hy => (heq y hy).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hmom.2, hzero, mul_zero, mul_zero]

end

end TwoFactorizations
