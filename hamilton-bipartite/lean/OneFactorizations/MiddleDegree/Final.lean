module

public import OneFactorizations.MiddleDegree.Central

@[expose] public section

/-!
# The number of `n`-regular graphs on `2n` vertices
-/

namespace OneFactorizations.MiddleDegree

open Finset MeasureTheory ProbabilityTheory Real Filter
open OneFactorizations.Entropy
open scoped Classical Topology NNReal ENNReal

noncomputable section

variable {N : ℕ}

/-! ## The expansion of `log cos` -/

lemma log_cos_expansion {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |-Real.log (Real.cos x) - x ^ 2 / 2 - x ^ 4 / 12| ≤ x ^ 6 / 3 ∧ 0 < Real.cos x := by
  have hc : 0 < Real.cos x := Real.cos_pos_of_le_one (hx.trans (by norm_num))
  refine ⟨?_, hc⟩
  set e : ℝ := Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) with he
  set y : ℝ := x ^ 2 with hy
  have hy0 : 0 ≤ y := sq_nonneg x
  have hy1 : y ≤ 1 / 4 := by
    rw [hy, ← sq_abs]; nlinarith [abs_nonneg x]
  have hb : |e| ≤ y ^ 3 * (7 / 4320) := by
    have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
    have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (by rw [hn]; linarith) (n := 6)
      (by norm_num)
    have hre : (Complex.exp ((x : ℂ) * Complex.I) -
        ∑ m ∈ range 6, ((x : ℂ) * Complex.I) ^ m / m.factorial).re = e := by
      rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, he, hy]
      congr 1
      simp only [sum_range_succ, sum_range_zero, mul_pow, Complex.add_re, Complex.zero_re]
      simp [Nat.factorial, pow_succ, Complex.div_re, Complex.normSq]
      ring
    have h1 := (Complex.abs_re_le_norm _).trans h
    rw [hre, hn] at h1
    have h6 : |x| ^ 6 = y ^ 3 := by rw [hy, ← sq_abs x]; ring
    rw [h6] at h1
    refine h1.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  set w : ℝ := y / 2 - y ^ 2 / 24 - e with hw
  have hcw : Real.cos x = 1 - w := by rw [hw, he]; ring
  have hy2 : y ^ 2 ≤ y / 4 := by nlinarith
  have hy3 : y ^ 3 ≤ y ^ 2 / 4 := by nlinarith [sq_nonneg y]
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hwy : w ≤ y / 2 := by rw [hw]; nlinarith [sq_nonneg y]
  have hw1 : w ≤ 1 / 2 := by linarith
  have hl := OneFactorizations.RegularGraphs.log_one_sub_three hw0 hw1
  rw [← hcw] at hl
  have hw3 : w ^ 3 ≤ (y / 2) ^ 3 := pow_le_pow_left₀ hw0 hwy 3
  have e4 : x ^ 4 = y ^ 2 := by rw [hy]; ring
  have e6 : x ^ 6 = y ^ 3 := by rw [hy]; ring
  rw [e4, e6]
  have hd : |w - y / 2| ≤ y ^ 2 / 20 := by
    rw [abs_le, hw]
    constructor <;> nlinarith [sq_nonneg y]
  have hs : |w + y / 2| ≤ y := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have hp : |(w - y / 2) * (w + y / 2)| ≤ y ^ 2 / 20 * y := by
    rw [abs_mul]
    exact mul_le_mul hd hs (abs_nonneg _) (by positivity)
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have hy3' : 0 ≤ y ^ 3 := pow_nonneg hy0 3
  have key : w + w ^ 2 / 2 - y / 2 - y ^ 2 / 12 = -e + (w - y / 2) * (w + y / 2) / 2 := by
    rw [hw]; ring
  rw [abs_le]
  constructor <;> nlinarith

/-- `r(u) = -log cos (u/2) - u²/8`. -/
def rr (u : ℝ) : ℝ := -Real.log (Real.cos (u / 2)) - u ^ 2 / 8

lemma rr_bound {u : ℝ} (hu : |u| ≤ 1) :
    |rr u - u ^ 4 / 192| ≤ u ^ 6 / 192 ∧ 0 ≤ rr u ∧
      Real.cos (u / 2) = Real.exp (-(u ^ 2) / 8) * Real.exp (-rr u) := by
  have hx : |u / 2| ≤ 1 / 2 := by rw [abs_div, abs_two]; linarith
  obtain ⟨h, hc⟩ := log_cos_expansion hx
  have e : -Real.log (Real.cos (u / 2)) - (u / 2) ^ 2 / 2 - (u / 2) ^ 4 / 12 =
      rr u - u ^ 4 / 192 := by unfold rr; ring
  have e6 : (u / 2) ^ 6 / 3 = u ^ 6 / 192 := by ring
  rw [e, e6] at h
  refine ⟨h, ?_, ?_⟩
  · have h1 := (abs_le.1 h).1
    have h2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    have h3 : u ^ 6 ≤ u ^ 4 := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ u ^ 4 by positivity)
      nlinarith
    linarith
  · rw [← Real.exp_add, show -(u ^ 2) / 8 + -rr u = Real.log (Real.cos (u / 2)) by unfold rr; ring,
      Real.exp_log hc]

/-! ## The central integral -/

def small (N : ℕ) : Set (Fin N → ℝ) := {θ | ∀ j, |θ j| ≤ dl}

def Rr (θ : Fin N → ℝ) : ℝ := ∑ p ∈ pairs N, rr (θ p.1 + θ p.2)

def gS (x : ℝ) : ℂ := Complex.exp (-(x : ℂ) ^ 2 / 8 - Complex.I / 2 * x)

lemma norm_gS (x : ℝ) : ‖gS x‖ ≤ 1 := by
  unfold gS
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  have : (-(x : ℂ) ^ 2 / 8 - Complex.I / 2 * x).re = -x ^ 2 / 8 := by
    simp [pow_two, Complex.div_re, Complex.div_im, Complex.normSq]
  rw [this]
  have := sq_nonneg x
  linarith

lemma continuous_gS : Continuous gS := by unfold gS; fun_prop

lemma sum_pairs_sq (θ : Fin N → ℝ) :
    ∑ p ∈ pairs N, (θ p.1 + θ p.2) ^ 2 = ((N : ℝ) - 2) * (∑ j, θ j ^ 2) + Sm θ ^ 2 := by
  have s := sum_pairs_sym N (fun a b => (θ a + θ b) ^ 2) (fun a b => by rw [add_comm])
  have s2 : (∑ a, ∑ b, (θ a + θ b) ^ 2) = 2 * (N : ℝ) * (∑ j, θ j ^ 2) + 2 * Sm θ ^ 2 := by
    unfold Sm
    simp only [add_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, ← sum_mul]
    ring
  have s3 : ∑ a, (θ a + θ a) ^ 2 = 4 * ∑ j, θ j ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [s2, s3] at s
  linarith

lemma Fc_small (hN : 16 ≤ N) {θ : Fin N → ℝ} (hθ : θ ∈ small N) :
    Fc θ = (Zs N : ℂ) * (((∏ j, gaussianPDFReal 0 (vv N) (θ j) : ℝ) : ℂ) *
      ((Real.exp (-Rr θ) : ℂ) * gS (Sm θ))) := by
  have hu : ∀ p : Fin N × Fin N, |θ p.1 + θ p.2| ≤ 1 := by
    intro p
    refine (abs_add_le _ _).trans ?_
    have h1 := hθ p.1
    have h2 := hθ p.2
    unfold dl at h1 h2
    linarith
  have hP : Pc θ = Real.exp (-(∑ p ∈ pairs N, (θ p.1 + θ p.2) ^ 2) / 8) * Real.exp (-Rr θ) := by
    unfold Pc Rr
    rw [← sum_neg_distrib, ← sum_neg_distrib, sum_div, Real.exp_sum, Real.exp_sum,
      ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => (rr_bound (hu p)).2.2
  have hZ := (Zs_pos hN).ne'
  have e : Real.exp (-(∑ p ∈ pairs N, (θ p.1 + θ p.2) ^ 2) / 8) =
      Real.exp (-(((N : ℝ) - 2) * ∑ j, θ j ^ 2) / 8) * Real.exp (-(Sm θ ^ 2) / 8) := by
    rw [← Real.exp_add, sum_pairs_sq]; congr 1; ring
  unfold Fc gS
  rw [hP, prod_pdf hN, e, Complex.exp_sub]
  have e2 : Complex.exp (-(Sm θ : ℂ) ^ 2 / 8) = (Real.exp (-(Sm θ ^ 2) / 8) : ℂ) := by
    push_cast; rfl
  rw [e2, neg_mul, Complex.exp_neg]
  have hZ' : (Zs N : ℂ) ≠ 0 := by exact_mod_cast hZ
  generalize Real.exp (-(((N : ℝ) - 2) * ∑ j, θ j ^ 2) / 8) = A
  generalize Real.exp (-(Sm θ ^ 2) / 8) = B
  generalize Real.exp (-Rr θ) = C
  push_cast
  field_simp

def Jn (N : ℕ) : ℂ :=
  ∫ θ, (small N).indicator (fun θ => (Real.exp (-Rr θ) : ℂ) * gS (Sm θ)) θ ∂(gm N)

def Kn (N : ℕ) : ℂ := ∫ θ, gS (Sm θ) ∂(gm N)

lemma small_subset_box : small N ⊆ box N := by
  intro θ hθ j _
  have h := abs_le.1 (hθ j)
  unfold dl at h
  have := pi_gt_three
  exact ⟨by linarith, by linarith⟩

lemma integral_small (hN : 16 ≤ N) :
    ∫ θ in box N, (small N).indicator Fc θ = (Zs N : ℂ) * Jn N := by
  unfold Jn
  rw [integral_gm hN, ← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    dsimp only
    by_cases h : θ ∈ small N
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Fc_small hN h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero, mul_zero]
  · intro θ h
    exact Set.indicator_of_notMem (fun c => h (small_subset_box c)) _

/-- The total error of the central region. -/
def bJ (N : ℕ) : ℝ :=
  (N : ℝ) * ((vv N : ℝ) ^ 2 * 3) / dl ^ 4 + bT N +
    (N : ℝ) ^ 2 * ((2 * (vv N : ℝ)) ^ 3 * 15) / 192

lemma measurable_Rr : Measurable (Rr (N := N)) := by
  unfold Rr rr
  refine Finset.measurable_sum _ fun p _ => ?_
  have h : Measurable fun θ : Fin N → ℝ => θ p.1 + θ p.2 := by fun_prop
  exact (Real.measurable_log.comp (Real.continuous_cos.measurable.comp (h.div_const 2))).neg.sub
    ((h.pow_const 2).div_const 8)

lemma norm_Jn_sub (hN : 16 ≤ N) :
    ‖Jn N - (Real.exp (-(1 / 2)) : ℂ) * Kn N‖ ≤ bJ N := by
  set f : (Fin N → ℝ) → ℂ :=
    (small N).indicator (fun θ => (Real.exp (-Rr θ) : ℂ) * gS (Sm θ)) with hf
  set g : (Fin N → ℝ) → ℂ := fun θ => (Real.exp (-(1 / 2)) : ℂ) * gS (Sm θ) with hg
  set h1 : (Fin N → ℝ) → ℝ := fun θ => (∑ j, θ j ^ 4) / dl ^ 4 with hh1
  set h2 : (Fin N → ℝ) → ℝ := fun θ => |Tq θ - 1 / 2| with hh2
  set h3 : (Fin N → ℝ) → ℝ := fun θ => (∑ p ∈ pairs N, (θ p.1 + θ p.2) ^ 6) / 192 with hh3
  have hgm : Measurable fun θ : Fin N → ℝ => gS (Sm θ) :=
    (continuous_gS.comp continuous_Sm).measurable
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
      have e : f θ - g θ = ((Real.exp (-Rr θ) - Real.exp (-(1 / 2)) : ℝ) : ℂ) * gS (Sm θ) := by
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
      refine (mul_le_of_le_one_right (abs_nonneg _) (norm_gS _)).trans ?_
      linarith
    · have e : f θ - g θ = -g θ := by
        rw [hf, Set.indicator_of_notMem h, zero_sub]
      have hg1 : ‖g θ‖ ≤ 1 := by
        rw [hg]
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (norm_gS _)).trans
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
  have i1 : Integrable h1 (gm N) :=
    (integrable_finsetSum _ fun j _ => integrable_coord_pow j 4).div_const _
  have i2 : Integrable h2 (gm N) :=
    ((memLp_Tq.integrable (by norm_num)).sub (integrable_const _)).abs
  have i3 : Integrable h3 (gm N) :=
    (integrable_finsetSum _ fun p _ => integrable_pair_pow p.1 p.2 6).div_const _
  have ig : Integrable g (gm N) := by
    refine Integrable.const_mul ?_ _
    exact Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun _ => norm_gS _)
  have if' : Integrable f (gm N) := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_small
    have hm : Measurable fun θ : Fin N → ℝ => (Real.exp (-Rr θ) : ℂ) * gS (Sm θ) :=
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_Rr.neg)).mul hgm
    refine Integrable.of_bound hm.aestronglyMeasurable.restrict 1 ?_
    refine ae_restrict_of_forall_mem measurableSet_small fun θ hθ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_one₀ (Real.exp_le_one_iff.2 ?_) (norm_nonneg _) (norm_gS _)
    have := (hRsmall θ hθ).1
    linarith
  have e : Jn N - (Real.exp (-(1 / 2)) : ℂ) * Kn N = ∫ θ, (f θ - g θ) ∂(gm N) := by
    rw [integral_sub if' ig]
    unfold Jn Kn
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

lemma tendsto_vvN : Tendsto (fun N : ℕ => (N : ℝ) * (4 / ((N : ℝ) - 2))) atTop (𝓝 4) := by
  have h : Tendsto (fun N : ℕ => (4 : ℝ) / (1 - 2 / (N : ℝ))) atTop (𝓝 (4 / (1 - 0))) :=
    Tendsto.div tendsto_const_nhds
      (Tendsto.sub tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)))
      (by norm_num)
  rw [sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 16] with N hN
  have h' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) ≠ 0 := by linarith
  have h2 : (N : ℝ) - 2 ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) - 2 := by linarith
    exact this.ne'
  field_simp

/-- `u N = N * 4/(N-2)`, and `1/N`, as used in the limits. -/
lemma tendsto_bJ : Tendsto bJ atTop (𝓝 0) := by
  set u : ℕ → ℝ := fun N => (N : ℝ) * (4 / ((N : ℝ) - 2)) with hu
  set t : ℕ → ℝ := fun N => (N : ℝ)⁻¹ with ht
  have hu4 : Tendsto u atTop (𝓝 4) := tendsto_vvN
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  set F : ℕ → ℝ := fun N =>
    u N ^ 2 * t N * 3 / dl ^ 4 +
      (|u N ^ 2 * (1 - t N) * (1 / 32) - 1 / 2| + √(4 * u N ^ 4 * t N * 1680 / 192 ^ 2)) +
      u N ^ 3 * t N * (8 * 15) / 192 with hF
  have hFt : Tendsto F atTop (𝓝 (4 ^ 2 * 0 * 3 / dl ^ 4 +
      (|4 ^ 2 * (1 - 0) * (1 / 32) - 1 / 2| + √(4 * 4 ^ 4 * 0 * 1680 / 192 ^ 2)) +
      4 ^ 3 * 0 * (8 * 15) / 192)) := by
    refine Tendsto.add (Tendsto.add ?_ (Tendsto.add ?_ ?_)) ?_
    · exact (((hu4.pow 2).mul ht0).mul_const 3).div_const _
    · exact ((((hu4.pow 2).mul (ht0.const_sub 1)).mul_const _).sub_const _).abs
    · exact ((((hu4.pow 4).const_mul 4).mul ht0).mul_const _).div_const _ |>.sqrt
    · exact (((hu4.pow 3).mul ht0).mul_const _).div_const _
  have e0 : (4 : ℝ) ^ 2 * 0 * 3 / dl ^ 4 +
      (|4 ^ 2 * (1 - 0) * (1 / 32) - 1 / 2| + √(4 * 4 ^ 4 * 0 * 1680 / 192 ^ 2)) +
      4 ^ 3 * 0 * (8 * 15) / 192 = 0 := by norm_num
  rw [e0] at hFt
  refine hFt.congr' ?_
  filter_upwards [eventually_ge_atTop 16] with N hN
  have h' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) ≠ 0 := by linarith
  have h2 : (N : ℝ) - 2 ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) - 2 := by linarith
    exact this.ne'
  unfold bJ bT
  rw [coe_vv hN, Nat.cast_choose_two]
  simp only [hF, hu, ht]
  congr 1
  · congr 1
    · field_simp
    · congr 1
      · congr 1
        field_simp
        ring
      · congr 1
        field_simp
  · field_simp
    ring

lemma map_Sm (hN : 16 ≤ N) : (gm N).map Sm = gaussianReal 0 (N * vv N) := by
  have hm : Measurable (Sm (N := N)) := continuous_Sm.measurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_gaussianReal,
    integral_map hm.aemeasurable (by fun_prop)]
  have e : ∀ θ : Fin N → ℝ, Complex.exp ((t : ℂ) * (Sm θ : ℂ) * Complex.I) =
      ∏ j, Complex.exp ((t : ℂ) * (θ j : ℂ) * Complex.I) := by
    intro θ
    rw [← Complex.exp_sum]
    unfold Sm
    push_cast
    rw [mul_sum, sum_mul]
  simp only [e]
  unfold gm
  rw [integral_fintype_prod_eq_prod
    (f := fun _ (x : ℝ) => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))]
  simp only [← charFun_apply_real, charFun_gaussianReal]
  rw [prod_const, card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma gauss_gS {s : ℝ≥0} (hs : s ≠ 0) :
    ∫ x, gS x ∂(gaussianReal 0 s) =
      (((√(2 * π * s))⁻¹ * √(π / (1 / (2 * (s : ℝ)) + 1 / 8)) *
        Real.exp (-(1 / (16 * (1 / (2 * (s : ℝ)) + 1 / 8)))) : ℝ) : ℂ) := by
  have hs0 : (0 : ℝ) < s := by
    have : (0 : ℝ≥0) < s := pos_iff_ne_zero.2 hs
    exact_mod_cast this
  set a : ℝ := 1 / (2 * (s : ℝ)) + 1 / 8 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  rw [integral_gaussianReal_eq_integral_smul hs]
  have e : ∀ x : ℝ, gaussianPDFReal 0 s x • gS x = ((√(2 * π * s))⁻¹ : ℝ) *
      Complex.exp (((-a : ℝ) : ℂ) * x ^ 2 + (-(Complex.I / 2)) * x + 0) := by
    intro x
    unfold gaussianPDFReal gS
    rw [Complex.real_smul, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    rw [ha]
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, integral_cexp_quadratic
    (by rw [Complex.ofReal_re]; linarith)]
  have e1 : (π : ℂ) / -((-a : ℝ) : ℂ) = ((π / a : ℝ) : ℂ) := by push_cast; rw [neg_neg]
  have e2 : (0 : ℂ) - (-(Complex.I / 2)) ^ 2 / (4 * ((-a : ℝ) : ℂ)) = ((-(1 / (16 * a)) : ℝ) : ℂ) := by
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    rw [neg_sq, div_pow, Complex.I_sq]
    push_cast
    field_simp
    ring
  have e3 : ((π / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√(π / a) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [e1, e2, e3, ← Complex.ofReal_exp]
  push_cast
  ring

lemma tendsto_Kn : Tendsto Kn atTop (𝓝 ((Real.exp (-(1 / 4)) / √2 : ℝ) : ℂ)) := by
  set u : ℕ → ℝ := fun N => (N : ℝ) * (4 / ((N : ℝ) - 2)) with hu
  have hu4 : Tendsto u atTop (𝓝 4) := tendsto_vvN
  set k : ℝ → ℝ := fun s => (√(2 * π * s))⁻¹ * √(π / (1 / (2 * s) + 1 / 8)) *
    Real.exp (-(1 / (16 * (1 / (2 * s) + 1 / 8)))) with hk
  have hp := pi_pos
  have hc : ContinuousAt k 4 := by
    have h1 : ContinuousAt (fun s : ℝ => 1 / (2 * s) + 1 / 8) 4 :=
      (continuousAt_const.div (continuousAt_id.const_mul 2) (by norm_num)).add continuousAt_const
    have h2 : (1 / (2 * (4 : ℝ)) + 1 / 8) ≠ 0 := by norm_num
    refine (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_)
    · exact ((continuousAt_id.const_mul (2 * π)).sqrt).inv₀
        (Real.sqrt_pos.2 (show (0 : ℝ) < 2 * π * 4 by positivity)).ne'
    · exact (continuousAt_const.div h1 h2).sqrt
    · exact (continuousAt_const.div (h1.const_mul 16) (mul_ne_zero (by norm_num) h2)).neg.rexp
  have hk4 : k 4 = Real.exp (-(1 / 4)) / √2 := by
    rw [hk]
    dsimp only
    have e1 : (1 / (2 * (4 : ℝ)) + 1 / 8) = 1 / 4 := by norm_num
    have e2 : -(1 / (16 * (1 / 4 : ℝ))) = -(1 / 4) := by norm_num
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
  have h1 : Kn N = ∫ x, gS x ∂(gaussianReal 0 (N * vv N)) := by
    unfold Kn
    rw [← map_Sm hN, integral_map continuous_Sm.aemeasurable
      continuous_gS.aestronglyMeasurable]
  rw [h1, gauss_gS hN0, e]
  rfl

lemma tendsto_Jn : Tendsto Jn atTop (𝓝 ((Real.exp (-(3 / 4)) / √2 : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun N => Jn N - (Real.exp (-(1 / 2)) : ℂ) * Kn N) atTop (𝓝 0) :=
    squeeze_zero_norm' (by
      filter_upwards [eventually_ge_atTop 16] with N hN
      exact norm_Jn_sub hN) tendsto_bJ
  have h := h1.add (tendsto_Kn.const_mul (Real.exp (-(1 / 2)) : ℂ))
  have e : (0 : ℂ) + (Real.exp (-(1 / 2)) : ℂ) * ((Real.exp (-(1 / 4)) / √2 : ℝ) : ℂ) =
      ((Real.exp (-(3 / 4)) / √2 : ℝ) : ℂ) := by
    have : Real.exp (-(3 / 4)) = Real.exp (-(1 / 2)) * Real.exp (-(1 / 4)) := by
      rw [← Real.exp_add]; norm_num
    rw [this]; push_cast; ring
  rw [e] at h
  refine h.congr fun N => ?_
  ring

end

end OneFactorizations.MiddleDegree
