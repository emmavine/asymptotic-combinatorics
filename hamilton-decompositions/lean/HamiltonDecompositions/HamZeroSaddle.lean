module

public import HamiltonDecompositions.HamZeroReduction
public import OneFactorizations.SaddlePoint.Saddle

/-!
# The saddle point

`integral_add_ne_zero` is `OneFactorizations.Saddle.integral_ne_zero` with the bound on `g` replaced by a bound on
the whole integrand away from `1`, and with an extra term `r` of size `exp (-2n)`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Complex Set Filter MeasureTheory Metric OneFactorizations.Saddle
open scoped Topology Real Nat

noncomputable section

theorem integral_add_ne_zero : ∀ᶠ n : ℕ in atTop, ∀ (g : ℝ → ℂ) (F : ℂ → ℂ),
    (∀ z ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ F z) →
    (∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖F z‖ ≤ δ * n) →
    (∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), g x = Complex.exp (F x)) →
    (∀ x : ℝ, 0 < x → (x ≤ 3 / 4 ∨ 5 / 4 < x) →
      x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) * ‖g x‖ ≤
        Real.exp (δ * n) * (n + 1) * (4 * Real.exp (-n) * Real.exp (-(n / 125))) * maj x) →
    IntegrableOn (fun x : ℝ => ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) * g x)
      (Ioi 0) →
    ∀ r : ℂ, ‖r‖ ≤ Real.exp (-(2 * n)) →
    (∫ x in Ioi (0 : ℝ), ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) * g x) + r ≠ 0 := by
  filter_upwards [eventually_gap (4 * (∫ x in Ioi (0 : ℝ), maj x) + 1), eventually_ge_atTop 16]
    with n hgap hn g F hF hM hg htail hint r hr h0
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
        ((∫ x in Ioi (0 : ℝ) \ Ioc (3 / 4) (5 / 4), I x) + r) := by
    have h6 : (∫ x in Ioi (0 : ℝ), I x) + r = 0 := h0
    rw [hsplit, ← hreal] at h6
    linear_combination h6
  rw [hrel] at hlow
  have htl' := (norm_add_le _ _).trans (add_le_add htl hr)
  have htri := hlow.trans ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
  have hfin := htri.trans (add_le_add (add_le_add h5 h3) htl')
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
  have htail2 : C * (n + 1) * Real.exp (-(n / 125)) * (Real.exp (-n) * Real.exp (δ * n)) +
      Real.exp (-(2 * n)) ≤ Real.exp (-n) * ((C + 1) * (n + 1) * Real.exp (-(n / 140))) := by
    have h1 := mul_le_mul_of_nonneg_left hdn
      (show 0 ≤ Real.exp (-(n : ℝ)) * (C * (n + 1)) by positivity)
    have h2 : Real.exp (-(2 * n)) ≤ Real.exp (-n) * ((n + 1) * Real.exp (-(n / 140))) := by
      have e : Real.exp (-(2 * (n : ℝ))) = Real.exp (-n) * Real.exp (-n) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      refine (Real.exp_le_exp.2 (show -(n : ℝ) ≤ -(n / 140) by linarith)).trans ?_
      exact le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith)
    linear_combination h1 + h2
  have hgap' := mul_lt_mul_of_pos_left hgap (Real.exp_pos (-(n : ℝ)))
  have h9 := hfin.trans (add_le_add le_rfl htail2)
  refine absurd hgap' (not_lt.2 ?_)
  linear_combination h9


/-- The Gamma integral, for a natural power. -/
lemma integral_pow_exp (m N : ℕ) (hN : 0 < N) :
    IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(N * y))) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), y ^ m * Real.exp (-(N * y)) = (m.factorial : ℝ) / (N : ℝ) ^ (m + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ)) (p := 1) (b := N)
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith) one_pos hN0
    refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one, neg_mul, Real.rpow_natCast]
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := N) (by positivity) hN0
    rw [add_sub_cancel_right] at h
    simp only [Real.rpow_natCast] at h
    rw [h, Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast, one_div, inv_pow]
    ring

set_option maxHeartbeats 400000 in
/-- The integrand away from `1`. -/
lemma tail_ham (N : ℕ) (hN : 4 ≤ N) (l : Polynomial ℂ) (F : ℂ → ℂ) (R : ℝ) (t : ℂ) (hdeg : l.natDegree ≤ N - 1)
    (hR : 4 * ‖t‖ ≤ R) (h : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ F z ∧ l.eval z = Complex.exp (F z) ∧
      ‖F z‖ ≤ δ / 2 * N) (y : ℝ) (hy0 : 0 < y) (hy : y ≤ 3 / 4 ∨ 5 / 4 < y) :
    y ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N * y)) *
        ‖l.eval (t / y) * ((y ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ≤
      Real.exp (δ * N) * (N + 1) * (4 * Real.exp (-N) * Real.exp (-(N / 125))) * maj y := by
  have hδ0 : (0 : ℝ) < δ := by norm_num [δ]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun y : ℝ => l.eval (t / (y : ℂ)) * ((y ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have e0 : l.eval (t / y) * ((y ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = g y := by rw [hg]
  rw [e0]
  have e1 : ∀ y : ℝ, 0 < y → y ^ ((N : ℝ) - 1 / 2) * y ^ (-(1 / 2) : ℝ) = y ^ (N - 1) := by
    intro y hy0
    rw [← Real.rpow_add hy0, ← Real.rpow_natCast, Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  have hmaj0 : 0 ≤ maj y := by unfold maj; positivity
  have hgn : ‖g y‖ = ‖l.eval (t / y)‖ * y ^ (-(1 / 2) : ℝ) := by
    simp only [hg]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
  have hexp : Real.exp (δ / 2 * N) ≤ Real.exp (δ * N) := by
    rw [Real.exp_le_exp]
    have := mul_nonneg hδ0.le hN0.le
    linarith
  have hty : ‖t / (y : ℂ)‖ = ‖t‖ / y := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hy0.le]
  rcases le_or_gt (1 / 4 : ℝ) y with h4 | h4
  · have hmem : ‖t / (y : ℂ)‖ ≤ R := by
      rw [hty, div_le_iff₀ hy0]
      have hR0 : 0 ≤ R := le_trans (mul_nonneg (by norm_num) (norm_nonneg t)) hR
      have := mul_le_mul_of_nonneg_left h4 hR0
      linarith
    have h1 := h _ hmem
    have hl : ‖l.eval (t / y)‖ ≤ Real.exp (δ * N) := by
      rw [h1.2.1, Complex.norm_exp]
      exact (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans h1.2.2)).trans hexp
    have h2 : y ^ (-(1 / 2) : ℝ) ≤ 2 := by
      have e : (1 / 4 : ℝ) ^ (-(1 / 2) : ℝ) = 2 := by
        rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        norm_num
      exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4) h4
        (by norm_num : (-(1 / 2) : ℝ) ≤ 0)).trans_eq e
    have h3 : y ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N * y)) ≤
        4 * Real.exp (-N) * Real.exp (-(N / 125)) * maj y := by
      refine le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_)) (tail_le N (by omega) y hy0 hy)
      have : (0 : ℝ) ≤ 1 / 1000 / y := by positivity
      linarith
    have h5 : ‖g y‖ ≤ Real.exp (δ * N) * 2 := by
      rw [hgn]
      exact mul_le_mul hl h2 (Real.rpow_nonneg hy0.le _) (Real.exp_nonneg _)
    refine (mul_le_mul h3 h5 (norm_nonneg _) (mul_nonneg (by positivity) hmaj0)).trans ?_
    have h6 : 0 ≤ Real.exp (δ * N) * (4 * Real.exp (-N) * Real.exp (-(N / 125)) * maj y) := by positivity
    have h7 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ N + 1 by linarith) h6
    linear_combination h7
  · -- the maximum modulus principle
    set P : Polynomial ℂ := ∑ s ∈ Finset.range N, Polynomial.C (l.coeff s * t ^ s) * Polynomial.X ^ (N - 1 - s)
      with hP
    have hPl : ∀ w : ℂ, w ≠ 0 → P.eval w = w ^ (N - 1) * l.eval (t / w) := by
      intro w hw
      rw [hP, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (show l.natDegree < N by omega),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      have e : w ^ (N - 1) = w ^ (N - 1 - s) * w ^ s := by rw [← pow_add]; congr 1; omega
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, e, div_pow]
      field_simp
    have hmax : ‖P.eval (y : ℂ)‖ ≤ (1 / 4 : ℝ) ^ (N - 1) * Real.exp (δ / 2 * N) := by
      have hr4 : (1 / 4 : ℝ) ≠ 0 := by norm_num
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (1 / 4))
        (f := fun z => P.eval z) isBounded_ball P.differentiable.diffContOnCl (fun z hz' => ?_) ?_
      · rw [frontier_ball _ hr4, mem_sphere_zero_iff_norm] at hz'
        have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz'; norm_num at hz'
        have htz : ‖t / z‖ ≤ R := by
          rw [norm_div, hz']
          linarith
        have h1 := h _ htz
        rw [hPl z hz0, norm_mul, norm_pow, hz', h1.2.1, Complex.norm_exp]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans h1.2.2))
          (by positivity)
      · refine subset_closure ?_
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hy0.le]
        exact h4
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have e2 : y ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N * y)) * ‖g y‖ =
        Real.exp (-(N * y)) * ‖P.eval (y : ℂ)‖ := by
      rw [hgn, hPl _ hyc, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy0.le, ← e1 y hy0]
      ring
    have h5 : Real.exp (-(N * y)) ≤ 1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      have := mul_nonneg hN0.le hy0.le
      linarith
    have h6 : (1 / 4 : ℝ) ^ (N - 1) ≤ 4 * (Real.exp (-N) * Real.exp (-(N / 125))) := by
      have e : (1 / 4 : ℝ) ^ (N - 1) = 4 * (1 / 4) ^ N := by
        rw [show (1 / 4 : ℝ) ^ N = (1 / 4) ^ (N - 1) * (1 / 4) by rw [← pow_succ]; congr 1; omega]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h7 : (1 / 4 : ℝ) ≤ Real.exp (-(1 + 1 / 125)) := by
        rw [Real.exp_neg, show (1 / 4 : ℝ) = 4⁻¹ by norm_num]
        refine inv_anti₀ (Real.exp_pos _) ?_
        rw [Real.exp_add]
        have h8 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 125) (by norm_num) (by norm_num)
        have h9 := mul_le_mul Real.exp_one_lt_three.le h8 (Real.exp_nonneg _) (by norm_num)
        norm_num at h9 ⊢
        linarith
      refine (pow_le_pow_left₀ (by norm_num) h7 N).trans_eq ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    have h10 : 1 ≤ maj y := by
      unfold maj
      have a1 : (2 : ℝ) ≤ y ^ (-(1 / 2) : ℝ) := by
        have e : (1 / 4 : ℝ) ^ (-(1 / 2) : ℝ) = 2 := by
          rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
          norm_num
        exact e.symm.trans_le (Real.rpow_le_rpow_of_nonpos hy0 h4.le (by norm_num : (-(1 / 2) : ℝ) ≤ 0))
      have a2 : (3 / 4 : ℝ) ≤ (y + 1) * Real.exp (-y) := by
        have a3 := Real.add_one_le_exp (-y)
        have a4 : Real.exp (-y) ≤ (y + 1) * Real.exp (-y) :=
          le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith)
        linarith
      rw [mul_assoc]
      have := mul_le_mul a1 a2 (by norm_num) (Real.rpow_nonneg hy0.le _)
      linarith
    rw [e2]
    refine (mul_le_mul h5 hmax (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    have h11 : (1 : ℝ) ≤ (N + 1) * maj y := by
      have := mul_le_mul (show (1 : ℝ) ≤ N + 1 by linarith) h10 zero_le_one (by positivity)
      rwa [one_mul] at this
    refine (mul_le_mul h6 hexp (Real.exp_nonneg _) (by positivity)).trans ?_
    have h12 : 0 ≤ Real.exp (δ * N) * (4 * Real.exp (-N) * Real.exp (-(N / 125))) := by positivity
    have h13 := mul_le_mul_of_nonneg_left h11 h12
    linear_combination h13

set_option maxHeartbeats 400000 in
theorem saddleStep : SaddleStep := by
  have hδ0 : (0 : ℝ) < δ := by norm_num [δ]
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [integral_add_ne_zero, eventually_ge_atTop 4000000] with N hmain hN l F R t hdeg hR h r hr
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (4000000 : ℝ) ≤ N := by exact_mod_cast hN
  set g : ℝ → ℂ := fun y => l.eval (t / y) * ((y ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) with hg
  set F' : ℂ → ℂ := fun z => F (t / z) - (1 / 2 : ℂ) * Complex.log z with hF'
  have hz : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), 1 / 2 ≤ ‖z‖ ∧ ‖t / z‖ ≤ R ∧ z ∈ slitPlane ∧
      ‖Complex.log z‖ ≤ 3 / 4 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : 1 / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at this
      linarith
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [norm_div, div_le_iff₀ (by linarith)]
      have hR0 : 0 ≤ R := le_trans (mul_nonneg (by norm_num) (norm_nonneg t)) hR
      have := mul_le_mul_of_nonneg_left h1 hR0
      linarith [norm_nonneg t]
    · have := Complex.mem_slitPlane_of_norm_lt_one (z := z - 1) (lt_of_le_of_lt hz (by norm_num))
      rwa [add_sub_cancel] at this
    · have := Complex.norm_log_one_add_half_le_self (z := z - 1) hz
      rw [add_sub_cancel] at this
      linarith
  have hF'd : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ F' z := by
    intro z h'
    obtain ⟨h1, h2, h3, -⟩ := hz z h'
    have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at h1; norm_num at h1
    have d1 : DifferentiableAt ℂ (fun z : ℂ => t / z) z := (differentiableAt_const t).div differentiableAt_id hz0
    have d2 : DifferentiableAt ℂ (fun z => F (t / z)) z :=
      DifferentiableAt.comp (f := fun z : ℂ => t / z) z (h _ h2).1 d1
    exact d2.sub ((differentiableAt_id.clog h3).const_mul _)
  have hF'n : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖F' z‖ ≤ δ * N := by
    intro z h'
    obtain ⟨-, h2, -, h4⟩ := hz z h'
    have e : ‖(1 / 2 : ℂ) * Complex.log z‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_two]
      linarith [norm_nonneg (Complex.log z)]
    refine (norm_sub_le _ _).trans ((add_le_add (h _ h2).2.2 e).trans ?_)
    unfold δ
    linarith
  have hgF : ∀ y ∈ Icc (3 / 4 : ℝ) (5 / 4), g y = Complex.exp (F' y) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by linarith [hy.1]
    have hmem : (y : ℂ) ∈ closedBall (1 : ℂ) (1 / 2) := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have h2 := (h _ (hz _ hmem).2.1).2.1
    simp only [hg, hF']
    rw [h2, sub_eq_add_neg, Complex.exp_add, Real.rpow_def_of_pos hy0, Complex.ofReal_exp,
      ← Complex.ofReal_log hy0.le]
    congr 2
    push_cast
    ring
  have e1 : ∀ y : ℝ, 0 < y → y ^ ((N : ℝ) - 1 / 2) * y ^ (-(1 / 2) : ℝ) = y ^ (N - 1) := by
    intro y hy0
    rw [← Real.rpow_add hy0, ← Real.rpow_natCast, Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  have htail := tail_ham N (by omega) l F R t hdeg hR h
  -- the integral
  set term : ℕ → ℝ → ℂ := fun s y =>
    l.coeff s * t ^ s * ((y ^ (N - 1 - s) * Real.exp (-(N * y)) : ℝ) : ℂ) with hterm
  have heq : ∀ y ∈ Ioi (0 : ℝ), ((y ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N * y)) : ℝ) : ℂ) * g y =
      ∑ s ∈ Finset.range N, term s y := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have e2 : ((y ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N * y)) : ℝ) : ℂ) * g y =
        ((y : ℂ) ^ (N - 1) * l.eval (t / y)) * ((Real.exp (-(N * y)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← e1 y hy0]
      simp only [hg]
      push_cast
      ring
    rw [e2, Polynomial.eval_eq_sum_range' (show l.natDegree < N by omega), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    have e : (y : ℂ) ^ (N - 1) = (y : ℂ) ^ (N - 1 - s) * (y : ℂ) ^ s := by rw [← pow_add]; congr 1; omega
    simp only [hterm]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, e, div_pow]
    field_simp
  have hint : ∀ s ∈ Finset.range N, IntegrableOn (term s) (Ioi 0) := fun s _ =>
    (Integrable.ofReal (integral_pow_exp (N - 1 - s) N (by omega)).1).const_mul _
  have hsum : IntegrableOn (fun y => ∑ s ∈ Finset.range N, term s y) (Ioi 0) := integrable_finsetSum _ hint
  have hval : ∫ y in Ioi (0 : ℝ), ((y ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N * y)) : ℝ) : ℂ) * g y =
      ∑ s ∈ Finset.range N, l.coeff s * t ^ s * ((N - 1 - s).factorial : ℂ) / (N : ℂ) ^ (N - s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    simp only [hterm]
    rw [integral_const_mul, integral_complex_ofReal, (integral_pow_exp (N - 1 - s) N (by omega)).2,
      show N - 1 - s + 1 = N - s by omega]
    push_cast
    ring
  rw [← hval]
  refine hmain g F' hF'd hF'n hgF htail ?_ r hr
  exact hsum.congr_fun (fun y hy => (heq y hy).symm) measurableSet_Ioi

end

end HamiltonDecompositions
