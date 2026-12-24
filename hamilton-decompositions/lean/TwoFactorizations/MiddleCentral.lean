module

public import TwoFactorizations.MiddleFourier

/-!
# The central region and the decomposition of the integral, with the shift `s`

Adapted from `MiddleDegree/Final.lean` and of the beginning of `MiddleDegree/Main.lean` of the library `OneFactorizations`.
The Gaussian integral of `e^{-S²/8 + i s S}` tends to `e^{-s²}/√2`.
-/

@[expose] public section

namespace TwoFactorizations.Middle

open Finset MeasureTheory ProbabilityTheory Real Filter
open OneFactorizations (regs)
open OneFactorizations.MiddleDegree
open scoped Classical Topology NNReal ENNReal

noncomputable section

variable {N : ℕ}

def gs (s x : ℝ) : ℂ := Complex.exp (-(x : ℂ) ^ 2 / 8 + Complex.I * s * x)

lemma norm_gs (s x : ℝ) : ‖gs s x‖ ≤ 1 := by
  unfold gs
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  have : (-(x : ℂ) ^ 2 / 8 + Complex.I * s * x).re = -x ^ 2 / 8 := by
    simp [pow_two, Complex.div_re, Complex.normSq]
  rw [this]
  have := sq_nonneg x
  linarith

lemma continuous_gs (s : ℝ) : Continuous (gs s) := by unfold gs; fun_prop

lemma Fs_small (s : ℝ) (hN : 16 ≤ N) {θ : Fin N → ℝ} (hθ : θ ∈ small N) :
    Fs s θ = (Zs N : ℂ) * (((∏ j, gaussianPDFReal 0 (vv N) (θ j) : ℝ) : ℂ) *
      ((Real.exp (-Rr θ) : ℂ) * gs s (Sm θ))) := by
  have h := Fc_small hN hθ
  have e1 : Fs s θ = Fc θ * Complex.exp (Complex.I * (s + 1 / 2) * Sm θ) := by
    unfold Fs Fc
    rw [mul_assoc (Pc θ : ℂ), ← Complex.exp_add]
    congr 2; ring
  have e2 : gs s (Sm θ) = gS (Sm θ) * Complex.exp (Complex.I * (s + 1 / 2) * Sm θ) := by
    unfold gs gS
    rw [← Complex.exp_add]
    congr 1; ring
  rw [e1, h, e2]
  ring

def Js (s : ℝ) (N : ℕ) : ℂ :=
  ∫ θ, (small N).indicator (fun θ => (Real.exp (-Rr θ) : ℂ) * gs s (Sm θ)) θ ∂(gm N)

def Ks (s : ℝ) (N : ℕ) : ℂ := ∫ θ, gs s (Sm θ) ∂(gm N)

lemma integral_small_s (s : ℝ) (hN : 16 ≤ N) :
    ∫ θ in box N, (small N).indicator (Fs s) θ = (Zs N : ℂ) * Js s N := by
  unfold Js
  rw [integral_gm hN, ← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    dsimp only
    by_cases h : θ ∈ small N
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Fs_small s hN h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero, mul_zero]
  · intro θ h
    exact Set.indicator_of_notMem (fun c => h (small_subset_box c)) _

lemma int_h1 : Integrable (fun θ : Fin N → ℝ => (∑ j, θ j ^ 4) / dl ^ 4) (gm N) := by
  have h : Integrable (fun θ : Fin N → ℝ => ∑ j, θ j ^ 4) (gm N) :=
    integrable_finsetSum _ fun j _ => integrable_coord_pow j 4
  exact h.div_const _
lemma int_h3 : Integrable (fun θ : Fin N → ℝ => (∑ p ∈ pairs N, (θ p.1 + θ p.2) ^ 6) / 192) (gm N) := by
  have h : Integrable (fun θ : Fin N → ℝ => ∑ p ∈ pairs N, (θ p.1 + θ p.2) ^ 6) (gm N) :=
    integrable_finsetSum _ fun p _ => integrable_pair_pow p.1 p.2 6
  exact h.div_const _
lemma int_h2 : Integrable (fun θ : Fin N → ℝ => |Tq θ - 1 / 2|) (gm N) := by
  have h : Integrable (Tq (N := N)) (gm N) := memLp_Tq.integrable (by norm_num)
  exact (h.sub (integrable_const _)).abs

lemma norm_Js_sub (s : ℝ) (N : ℕ) :
    ‖Js s N - (Real.exp (-(1 / 2)) : ℂ) * Ks s N‖ ≤ bJ N := by
  set f : (Fin N → ℝ) → ℂ :=
    (small N).indicator (fun θ => (Real.exp (-Rr θ) : ℂ) * gs s (Sm θ)) with hf
  set g : (Fin N → ℝ) → ℂ := fun θ => (Real.exp (-(1 / 2)) : ℂ) * gs s (Sm θ) with hg
  set h1 : (Fin N → ℝ) → ℝ := fun θ => (∑ j, θ j ^ 4) / dl ^ 4 with hh1
  set h2 : (Fin N → ℝ) → ℝ := fun θ => |Tq θ - 1 / 2| with hh2
  set h3 : (Fin N → ℝ) → ℝ := fun θ => (∑ p ∈ pairs N, (θ p.1 + θ p.2) ^ 6) / 192 with hh3
  have hgm : Measurable fun θ : Fin N → ℝ => gs s (Sm θ) :=
    ((continuous_gs s).comp continuous_Sm).measurable
  have hRsmall : ∀ θ ∈ small N, 0 ≤ Rr θ ∧
      |Rr θ - Tq θ| ≤ h3 θ := by
    intro θ hθ
    have hu : ∀ p : Fin N × Fin N, |θ p.1 + θ p.2| ≤ 1 := by
      intro p
      refine (abs_add_le _ _).trans ?_
      have a := hθ p.1
      have b := hθ p.2
      unfold dl at a b
      linarith
    refine ⟨sum_nonneg fun p _ => (rr_bound (hu p)).2.1, ?_⟩
    have e : Rr θ - Tq θ = ∑ p ∈ pairs N, (rr (θ p.1 + θ p.2) - (θ p.1 + θ p.2) ^ 4 / 192) := by
      unfold Rr Tq tq
      rw [sum_sub_distrib, sum_div]
    rw [e, hh3]
    dsimp only
    rw [sum_div]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => (rr_bound (hu p)).1)
  have h10 : ∀ θ, 0 ≤ h1 θ := fun θ =>
    div_nonneg (sum_nonneg fun j _ => by positivity) (by unfold dl; positivity)
  have h30 : ∀ θ, 0 ≤ h3 θ := fun θ =>
    div_nonneg (sum_nonneg fun p _ => Even.pow_nonneg (by decide) _) (by norm_num)
  have pt : ∀ θ, ‖f θ - g θ‖ ≤ h1 θ + h2 θ + h3 θ := by
    intro θ
    by_cases h : θ ∈ small N
    · obtain ⟨hR0, hR⟩ := hRsmall θ h
      have e : f θ - g θ = ((Real.exp (-Rr θ) - Real.exp (-(1 / 2)) : ℝ) : ℂ) * gs s (Sm θ) := by
        rw [hf, hg]
        simp only [Set.indicator_of_mem h]
        push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have lip : |Real.exp (-Rr θ) - Real.exp (-(1 / 2))| ≤ |Rr θ - 1 / 2| := by
        have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ b - a := by
          intro a b ha hab
          have m : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
          rw [abs_of_nonneg (by linarith)]
          have e : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
            rw [← Real.exp_add]; congr 1; ring
          have h1 := Real.add_one_le_exp (-(b - a))
          have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a)).le
          have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hab)
          nlinarith
        rcases le_total (Rr θ) (1 / 2) with c | c
        · rw [abs_sub_comm (Rr θ), abs_of_nonneg (show 0 ≤ 1 / 2 - Rr θ by linarith)]
          exact key _ _ hR0 c
        · rw [abs_sub_comm, abs_of_nonneg (show 0 ≤ Rr θ - 1 / 2 by linarith)]
          exact key _ _ (by norm_num) c
      have tri : |Rr θ - 1 / 2| ≤ h2 θ + h3 θ := by
        refine (abs_sub_le _ (Tq θ) _).trans ?_
        rw [hh2]; dsimp only; linarith
      have := h10 θ
      refine (mul_le_of_le_one_right (abs_nonneg _) (norm_gs s _)).trans ?_
      linarith
    · have e : f θ - g θ = -g θ := by
        rw [hf, Set.indicator_of_notMem h, zero_sub]
      have hg1 : ‖g θ‖ ≤ 1 := by
        rw [hg]
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (norm_gs s _)).trans
          (Real.exp_le_one_iff.2 (by norm_num))
      have h4 : 1 ≤ h1 θ := by
        have h' : ¬ ∀ j, |θ j| ≤ dl := h
        push Not at h'
        obtain ⟨j, hj⟩ := h'
        rw [hh1]
        dsimp only
        rw [one_le_div (by unfold dl; positivity)]
        have a : dl ^ 4 ≤ |θ j| ^ 4 :=
          pow_le_pow_left₀ (by unfold dl; norm_num) hj.le 4
        rw [show |θ j| ^ 4 = θ j ^ 4 from Even.pow_abs (by decide) _] at a
        exact a.trans (single_le_sum (f := fun j => θ j ^ 4) (fun _ _ => by positivity)
          (mem_univ j))
      have : 0 ≤ h2 θ := abs_nonneg _
      have := h30 θ
      rw [e, norm_neg]
      linarith
  have i1 : Integrable h1 (gm N) := int_h1
  have i2 : Integrable h2 (gm N) := int_h2
  have i3 : Integrable h3 (gm N) := int_h3
  have ig : Integrable g (gm N) := by
    refine Integrable.const_mul ?_ _
    exact Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun _ => norm_gs s _)
  have if' : Integrable f (gm N) := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_small
    have hm : Measurable fun θ : Fin N → ℝ => (Real.exp (-Rr θ) : ℂ) * gs s (Sm θ) :=
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_Rr.neg)).mul hgm
    refine Integrable.of_bound hm.aestronglyMeasurable.restrict 1 ?_
    refine ae_restrict_of_forall_mem measurableSet_small fun θ hθ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_one₀ (Real.exp_le_one_iff.2 ?_) (norm_nonneg _) (norm_gs s _)
    have := (hRsmall θ hθ).1
    linarith
  have e : Js s N - (Real.exp (-(1 / 2)) : ℂ) * Ks s N = ∫ θ, (f θ - g θ) ∂(gm N) := by
    rw [integral_sub if' ig]
    unfold Js Ks
    rw [hg, integral_const_mul]
  have b1 : ∫ θ, h1 θ ∂(gm N) = (N : ℝ) * ((vv N : ℝ) ^ 2 * 3) / dl ^ 4 := by
    rw [hh1]
    dsimp only
    rw [integral_div, integral_finsetSum _ fun j _ => integrable_coord_pow j 4]
    have : ∀ j : Fin N, ∫ θ, θ j ^ 4 ∂(gm N) = (vv N : ℝ) ^ 2 * 3 := by
      intro j
      have h := integral_coord_pow j 2
      rwa [show 2 * 2 = 4 by norm_num, mom4] at h
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have b3 : ∫ θ, h3 θ ∂(gm N) ≤ (N : ℝ) ^ 2 * ((2 * (vv N : ℝ)) ^ 3 * 15) / 192 := by
    rw [hh3]
    dsimp only
    rw [integral_div, integral_finsetSum _ fun p _ => integrable_pair_pow p.1 p.2 6]
    have : ∀ p ∈ pairs N, ∫ θ, (θ p.1 + θ p.2) ^ 6 ∂(gm N) = (2 * (vv N : ℝ)) ^ 3 * 15 := by
      intro p hp
      have h := integral_pair_pow (pairs_ne hp) 3
      rwa [show 2 * 3 = 6 by norm_num, mom6] at h
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have h4 : ((pairs N).card : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast card_pairs_le
    gcongr
  rw [e]
  refine (norm_integral_le_of_norm_le (g := fun θ => h1 θ + h2 θ + h3 θ) ((i1.add i2).add i3)
    (Eventually.of_forall pt)).trans ?_
  have i12 : Integrable (fun θ => h1 θ + h2 θ) (gm N) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, b1]
  have b2 : ∫ θ, h2 θ ∂(gm N) ≤ bT N := integral_Tq_half
  unfold bJ
  linarith

/-! ## Limits -/

lemma gauss_gs (s : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, gs s x ∂(gaussianReal 0 v) =
      (((√(2 * π * v))⁻¹ * √(π / (1 / (2 * (v : ℝ)) + 1 / 8)) *
        Real.exp (-(s ^ 2 / (4 * (1 / (2 * (v : ℝ)) + 1 / 8)))) : ℝ) : ℂ) := by
  have hs0 : (0 : ℝ) < v := by
    have : (0 : ℝ≥0) < v := pos_iff_ne_zero.2 hv
    exact_mod_cast this
  set a : ℝ := 1 / (2 * (v : ℝ)) + 1 / 8 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  rw [integral_gaussianReal_eq_integral_smul hv]
  have e : ∀ x : ℝ, gaussianPDFReal 0 v x • gs s x = ((√(2 * π * v))⁻¹ : ℝ) *
      Complex.exp (((-a : ℝ) : ℂ) * x ^ 2 + (Complex.I * s) * x + 0) := by
    intro x
    unfold gaussianPDFReal gs
    rw [Complex.real_smul, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    rw [ha]
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, integral_cexp_quadratic
    (by rw [Complex.ofReal_re]; linarith)]
  have e1 : (π : ℂ) / -((-a : ℝ) : ℂ) = ((π / a : ℝ) : ℂ) := by push_cast; rw [neg_neg]
  have e2 : (0 : ℂ) - (Complex.I * s) ^ 2 / (4 * ((-a : ℝ) : ℂ)) =
      ((-(s ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    rw [mul_pow, Complex.I_sq]
    push_cast
    field_simp
    ring
  have e3 : ((π / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√(π / a) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [e1, e2, e3, ← Complex.ofReal_exp]
  push_cast
  ring

lemma tendsto_Ks (s : ℝ) :
    Tendsto (Ks s) atTop (𝓝 ((Real.exp (-(s ^ 2)) / √2 : ℝ) : ℂ)) := by
  set u : ℕ → ℝ := fun N => (N : ℝ) * (4 / ((N : ℝ) - 2)) with hu
  have hu4 : Tendsto u atTop (𝓝 4) := tendsto_vvN
  set k : ℝ → ℝ := fun v => (√(2 * π * v))⁻¹ * √(π / (1 / (2 * v) + 1 / 8)) *
    Real.exp (-(s ^ 2 / (4 * (1 / (2 * v) + 1 / 8)))) with hk
  have hp := pi_pos
  have hc : ContinuousAt k 4 := by
    have h1 : ContinuousAt (fun s : ℝ => 1 / (2 * s) + 1 / 8) 4 :=
      (continuousAt_const.div (continuousAt_id.const_mul 2) (by norm_num)).add continuousAt_const
    have h2 : (1 / (2 * (4 : ℝ)) + 1 / 8) ≠ 0 := by norm_num
    refine (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_)
    · exact ((continuousAt_id.const_mul (2 * π)).sqrt).inv₀
        (Real.sqrt_pos.2 (show (0 : ℝ) < 2 * π * 4 by positivity)).ne'
    · exact (continuousAt_const.div h1 h2).sqrt
    · exact (continuousAt_const.div (h1.const_mul 4) (mul_ne_zero (by norm_num) h2)).neg.rexp
  have hk4 : k 4 = Real.exp (-(s ^ 2)) / √2 := by
    rw [hk]
    dsimp only
    have e1 : (1 / (2 * (4 : ℝ)) + 1 / 8) = 1 / 4 := by norm_num
    have e2 : -(s ^ 2 / (4 * (1 / 4 : ℝ))) = -(s ^ 2) := by ring
    have e3 : 2 * π * 4 = 2 * (π / (1 / 4)) := by ring
    have h4 : √(π / (1 / 4)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [e1, e2, e3, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv, mul_assoc (√2)⁻¹,
      inv_mul_cancel₀ h4, mul_one, inv_mul_eq_div]
  have h := (Complex.continuous_ofReal.tendsto _).comp (hc.tendsto.comp hu4)
  rw [hk4] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 16] with N hN
  have hN0 : (N : ℝ≥0) * vv N ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show N ≠ 0 by omega)) (vv_ne hN)
  have e : ((N * vv N : ℝ≥0) : ℝ) = u N := by
    rw [hu, NNReal.coe_mul, coe_vv hN]; norm_num
  have h1 : Ks s N = ∫ x, gs s x ∂(gaussianReal 0 (N * vv N)) := by
    unfold Ks
    rw [← map_Sm hN, integral_map continuous_Sm.aemeasurable
      (continuous_gs s).aestronglyMeasurable]
  rw [h1, gauss_gs s hN0, e]
  rfl

lemma tendsto_Js (s : ℝ) :
    Tendsto (Js s) atTop (𝓝 ((Real.exp (-(1 / 2) - s ^ 2) / √2 : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun N => Js s N - (Real.exp (-(1 / 2)) : ℂ) * Ks s N) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => norm_Js_sub s N) tendsto_bJ
  have h := h1.add ((tendsto_Ks s).const_mul (Real.exp (-(1 / 2)) : ℂ))
  have e : (0 : ℂ) + (Real.exp (-(1 / 2)) : ℂ) * ((Real.exp (-(s ^ 2)) / √2 : ℝ) : ℂ) =
      ((Real.exp (-(1 / 2) - s ^ 2) / √2 : ℝ) : ℂ) := by
    have : Real.exp (-(1 / 2) - s ^ 2) = Real.exp (-(1 / 2)) * Real.exp (-(s ^ 2)) := by
      rw [← Real.exp_add]; congr 1
    rw [this]; push_cast; ring
  rw [e] at h
  refine h.congr fun N => ?_
  ring

/-! ## The decomposition of the integral -/

lemma integrableOn_Fs (s : ℝ) : IntegrableOn (Fs (N := N) s) (box N) := integrable_box (continuous_Fs s)

lemma integral_decomp {r : ℕ} (hN : 16 ≤ N) (hr : Even (N * r)) :
    ‖(∫ θ in box N, Fs (((N : ℝ) - 1) / 2 - r) θ) -
      2 * ((Zs N : ℂ) * Js (((N : ℝ) - 1) / 2 - r) N)‖ ≤ bR N := by
  have tauF := Fs_tau hr
  set s : ℝ := ((N : ℝ) - 1) / 2 - r with hs
  have absP : ∀ θ : Fin N → ℝ, |Pc (tau θ)| = |Pc θ| := fun θ => by
    rw [← norm_Fs s, ← norm_Fs s, tauF]
  set S := small N with hS
  set S' := tau ⁻¹' small N with hS'
  have mS : MeasurableSet S := measurableSet_small'
  have mS' : MeasurableSet S' := measurable_tau mS
  have i1 : IntegrableOn (S.indicator (Fs s)) (box N) := (integrableOn_Fs s).indicator mS
  have i2 : IntegrableOn (S'.indicator (Fs s)) (box N) := (integrableOn_Fs s).indicator mS'
  have i3 : IntegrableOn ((restS N).indicator (Fs s)) (box N) :=
    (integrableOn_Fs s).indicator (mS.union mS').compl
  have split : ∀ θ, Fs s θ = S.indicator (Fs s) θ + S'.indicator (Fs s) θ +
      (restS N).indicator (Fs s) θ := by
    intro θ
    have hd : θ ∈ S → θ ∉ S' := fun h => tau_not_small (by omega) h
    by_cases h1 : θ ∈ S
    · have h2 := hd h1
      have h3 : θ ∉ restS N := fun c => c (Or.inl h1)
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
        add_zero, add_zero]
    · by_cases h2 : θ ∈ S'
      · have h3 : θ ∉ restS N := fun c => c (Or.inr h2)
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3,
          add_zero, zero_add]
      · have h3 : θ ∈ restS N := fun c => c.elim h1 h2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3,
          zero_add, zero_add]
  have e2 : ∫ θ in box N, S'.indicator (Fs s) θ = ∫ θ in box N, S.indicator (Fs s) θ := by
    rw [← integral_tau (f := S.indicator (Fs s)) ((continuous_Fs s).stronglyMeasurable.indicator mS)]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    dsimp only
    by_cases h : θ ∈ S'
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show tau θ ∈ S from h), tauF]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show tau θ ∉ S from h)]
  have e : (∫ θ in box N, Fs s θ) - 2 * ((Zs N : ℂ) * Js s N) =
      ∫ θ in box N, (restS N).indicator (Fs s) θ := by
    have i12 : IntegrableOn (fun θ => S.indicator (Fs s) θ + S'.indicator (Fs s) θ) (box N) :=
      i1.add i2
    rw [integral_congr_ae (μ := volume.restrict (box N)) (Eventually.of_forall split),
      integral_add i12 i3, integral_add i1 i2, e2, integral_small_s s hN]
    ring
  rw [e]
  set h : (Fin N → ℝ) → ℝ := (nearSet N).indicator fun θ => |Pc θ| with hh
  set c : ℝ := Real.exp (-(et * (N : ℝ) ^ 2 - 2 * (N : ℝ)) / 8) with hc
  have hsm : StronglyMeasurable h :=
    continuous_Pc.abs.stronglyMeasurable.indicator measurableSet_nearSet
  have ih : IntegrableOn h (box N) :=
    (integrable_box continuous_Pc.abs).indicator measurableSet_nearSet
  have iht : IntegrableOn (fun θ => h (tau θ)) (box N) := by
    have := (measurePreserving_tau (N := N)).integrable_comp hsm.aestronglyMeasurable
    exact this.2 ih
  have pt : ∀ θ, ‖(restS N).indicator (Fs s) θ‖ ≤ c + h θ + h (tau θ) := by
    intro θ
    have h0 : ∀ x, 0 ≤ h x := fun x => Set.indicator_nonneg (fun _ _ => abs_nonneg _) x
    have hc0 : 0 ≤ c := (Real.exp_pos _).le
    by_cases hr : θ ∈ restS N
    swap
    · rw [Set.indicator_of_notMem hr, norm_zero]
      have := h0 θ; have := h0 (tau θ); linarith
    rw [Set.indicator_of_mem hr, norm_Fs]
    have hr1 : ¬ ∀ j, |θ j| ≤ dl := fun c => hr (Or.inl c)
    have hr2 : ¬ ∀ j, |tau θ j| ≤ dl := fun c => hr (Or.inr c)
    by_cases hC : |Cs θ| ≤ (1 - et) * (N : ℝ)
    · have h1 : |Pc θ| ≤ c := Pc_far θ hC
      have := h0 θ; have := h0 (tau θ); linarith
    · rcases lt_abs.1 (not_le.1 hC) with hp | hp
      · have m : θ ∈ nearSet N := ⟨hp.le, hr1⟩
        have h1 : h θ = |Pc θ| := Set.indicator_of_mem m _
        have := h0 (tau θ); linarith
      · have m : tau θ ∈ nearSet N := ⟨by rw [Cs_tau]; exact hp.le, hr2⟩
        have h1 : h (tau θ) = |Pc θ| := by
          rw [hh, Set.indicator_of_mem m, absP]
        have := h0 θ; linarith
  have ic : IntegrableOn (fun _ : Fin N → ℝ => c) (box N) :=
    integrable_box continuous_const
  have ich : IntegrableOn (fun θ => c + h θ) (box N) := ic.add ih
  refine (norm_integral_le_of_norm_le (g := fun θ => c + h θ + h (tau θ)) (ich.add iht)
    (Eventually.of_forall pt)).trans ?_
  rw [integral_add ich iht, integral_add ic ih, integral_tau hsm, integral_const, volume_box,
    smul_eq_mul]
  have := integral_nearSet_le hN
  rw [← hh] at this
  unfold bR
  rw [← hc]
  linarith

end

end TwoFactorizations.Middle
