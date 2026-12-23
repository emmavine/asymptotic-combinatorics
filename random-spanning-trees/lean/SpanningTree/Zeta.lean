module

public import SpanningTree.Statement

/-!
# The homogeneous branching process and `ζ(3)`

For `0 < s < 1` and `x ≥ 0` the equation `f = s exp (-x (1 - f))` has a unique solution in `[0,1]`,
the generating function of the total size of a Poisson(`x`) branching process.  We show that
`∫₀^∞ ∫₀¹ f / s ds dx = ζ(3)`, by exchanging the order of integration.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SpanningTree

/-- The solution `f`, and the set of `y` below it. -/
lemma exists_fixed {x s : ℝ} (_hx : 0 ≤ x) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ f, 0 < f ∧ f < 1 ∧ f = s * Real.exp (-(x * (1 - f))) ∧
      ∀ y, 0 ≤ y → y ≤ 1 → (y < s * Real.exp (-(x * (1 - y))) ↔ y < f) := by
  let h : ℝ → ℝ := fun y => s * Real.exp (-(x * (1 - y))) - y
  have hcont : Continuous h := by fun_prop
  have h0 : 0 < h 0 := by simp only [h]; have := Real.exp_pos (-(x * (1 - 0))); nlinarith
  have h1 : h 1 < 0 := by simp only [h]; simp; linarith
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ Icc (0 : ℝ) 1, h f = 0 := by
    have := intermediate_value_Icc' zero_le_one hcont.continuousOn (show (0 : ℝ) ∈ Icc (h 1) (h 0)
      from ⟨h1.le, h0.le⟩)
    exact this
  have hfne0 : f ≠ 0 := fun h' => by rw [h'] at hf0; linarith
  have hfne1 : f ≠ 1 := fun h' => by rw [h'] at hf0; linarith
  have hf0' : 0 < f := lt_of_le_of_ne hf.1 (Ne.symm hfne0)
  have hf1' : f < 1 := lt_of_le_of_ne hf.2 hfne1
  have hconv : ConvexOn ℝ univ h := by
    have e1 : ConvexOn ℝ univ fun y : ℝ => Real.exp (-(x * (1 - y))) := by
      refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
      have := convexOn_exp.2 (mem_univ (-(x * (1 - a)))) (mem_univ (-(x * (1 - b)))) hp hq hpq
      simp only [smul_eq_mul] at *
      convert this using 2
      have : p = 1 - q := by linarith
      subst this; ring
    exact (e1.smul hs0.le).sub (concaveOn_id convex_univ)
  -- a point between `a` and `1`
  have key : ∀ a b, a < b → b < 1 → h a ≤ 0 → h b < 0 := by
    intro a b hab hb ha
    have h1a : 0 < 1 - a := by linarith
    have w1 : 0 ≤ (1 - b) / (1 - a) := div_nonneg (by linarith) h1a.le
    have w2 : 0 ≤ (b - a) / (1 - a) := div_nonneg (by linarith) h1a.le
    have w3 : (1 - b) / (1 - a) + (b - a) / (1 - a) = 1 := by field_simp; ring
    have := hconv.2 (mem_univ a) (mem_univ 1) w1 w2 w3
    simp only [smul_eq_mul] at this
    have e2 : (1 - b) / (1 - a) * a + (b - a) / (1 - a) * 1 = b := by field_simp; ring
    rw [e2] at this
    have p1 : (1 - b) / (1 - a) * h a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) h1a.le) ha
    have p2 : (b - a) / (1 - a) * h 1 < 0 :=
      mul_neg_of_pos_of_neg (div_pos (by linarith) h1a) h1
    linarith
  refine ⟨f, hf0', hf1', by simp only [h] at hf0; linarith, fun y _ hy1 => ?_⟩
  have hiff : (y < s * Real.exp (-(x * (1 - y)))) ↔ 0 < h y := by simp only [h]; exact sub_pos.symm
  rw [hiff]
  constructor
  · intro hy
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with h2 | h2
    · rw [← h2, hf0] at hy; exact lt_irrefl _ hy
    · rcases hy1.eq_or_lt with h3 | h3
      · rw [h3] at hy; linarith
      · have := key f y h2 h3 hf0.le; linarith
  · intro hy
    by_contra hle
    push Not at hle
    have := key y f hy hf1' hle; linarith

/-- Points below the solution. -/
def below (x s : ℝ) : Set ℝ := {y | y ∈ Ioo (0 : ℝ) 1 ∧ y < s * Real.exp (-(x * (1 - y)))}

/-- The generating function, as the length of an interval. -/
noncomputable def fp (x s : ℝ) : ℝ := (volume (below x s)).toReal

lemma fp_spec {x s : ℝ} (hx : 0 ≤ x) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < fp x s ∧ fp x s < 1 ∧ fp x s = s * Real.exp (-(x * (1 - fp x s))) ∧
      volume (below x s) = ENNReal.ofReal (fp x s) := by
  obtain ⟨f, h0, h1, h2, h3⟩ := exists_fixed hx hs0 hs1
  have h4 : below x s = Ioo 0 f := by
    ext y
    simp only [below, mem_setOf_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, (h3 y a.le b.le).1 c⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, b.trans h1⟩, (h3 y a.le (b.trans h1).le).2 b⟩
  have h5 : volume (below x s) = ENNReal.ofReal f := by rw [h4, Real.volume_Ioo, sub_zero]
  have h6 : fp x s = f := by rw [fp, h5, ENNReal.toReal_ofReal h0.le]
  rw [h6]; exact ⟨h0, h1, h2, h5⟩

/-- `∫₀¹ y^k (log y)² / 2 dy = 1 / (k+1)³`. -/
lemma lintegral_log_sq (k : ℕ) :
    ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ k * (Real.log y ^ 2 / 2))
      = ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 3) := by
  have himg : (fun w : ℝ => Real.exp (-w)) '' Ioi 0 = Ioo 0 1 := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Real.exp_pos _, by
        have := Real.exp_lt_exp.2 (show -w < 0 by simpa using hw)
        rwa [Real.exp_zero] at this⟩
    · rintro ⟨h0, h1⟩
      exact ⟨-Real.log y, by simpa using Real.log_neg h0 h1, by simp [Real.exp_log h0]⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f' := fun w => -Real.exp (-w))
    (fun w _ => by
      have := ((hasDerivAt_id' w).neg).exp
      simpa using this.hasDerivWithinAt)
    (fun a _ b _ h => neg_injective (Real.exp_injective h))]
  have hk : (0 : ℝ) < k + 1 := by positivity
  have e1 : ∀ w ∈ Ioi (0 : ℝ), ENNReal.ofReal |-Real.exp (-w)| *
      ENNReal.ofReal (Real.exp (-w) ^ k * (Real.log (Real.exp (-w)) ^ 2 / 2))
      = ENNReal.ofReal (1 / 2 * (w ^ ((3 : ℝ) - 1) * Real.exp (-((k + 1) * w)))) := by
    intro w hw
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Real.exp_nat_mul,
      show -(((k : ℝ) + 1) * w) = -w + k * -w by ring, Real.exp_add]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi e1]
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := (k : ℝ) + 1) (by norm_num) hk
  have hG : Real.Gamma 3 = 2 := by
    have := Real.Gamma_nat_eq_factorial 2
    norm_num at this; simpa using this
  have hne : ∫ w in Ioi (0 : ℝ), w ^ ((3 : ℝ) - 1) * Real.exp (-((k + 1) * w)) ≠ 0 := by
    rw [hint, hG]; positivity
  have hI : IntegrableOn (fun w : ℝ => w ^ ((3 : ℝ) - 1) * Real.exp (-((k + 1) * w))) (Ioi 0) := by
    by_contra h; exact hne (integral_undef h)
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)]
  · congr 1
    rw [integral_const_mul, hint, hG,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun w hw => ?_)
    have : 0 ≤ w ^ ((3 : ℝ) - 1) := Real.rpow_nonneg (le_of_lt hw) _
    simp only [Pi.zero_apply]; positivity

lemma zeta3_summable : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
  simpa using this

lemma lintegral_log_sq_div :
    ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.log y ^ 2 / 2 / (1 - y)) = ENNReal.ofReal zeta3 := by
  have e1 : ∀ y ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.log y ^ 2 / 2 / (1 - y))
      = ∑' k : ℕ, ENNReal.ofReal (y ^ k * (Real.log y ^ 2 / 2)) := by
    intro y hy
    have hg := (hasSum_geometric_of_lt_one hy.1.le hy.2).mul_right (Real.log y ^ 2 / 2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := hy.1; positivity) hg.summable, hg.tsum_eq]
    congr 1; field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioo e1, lintegral_tsum fun k => by fun_prop]
  simp_rw [lintegral_log_sq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) zeta3_summable, zeta3]

/-- `∫₀¹ log⁺(s/y) / s ds = (log y)² / 2`. -/
lemma lintegral_inner {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / s) * ENNReal.ofReal (Real.log (s / y) / (1 - y))
      = ENNReal.ofReal (Real.log y ^ 2 / 2 / (1 - y)) := by
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hsplit : Ioo (0 : ℝ) 1 = Ioc 0 y ∪ Ioo y 1 := (Ioc_union_Ioo_eq_Ioo hy.1.le hy.2).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) y) (Ioo y 1) :=
    Set.disjoint_left.2 fun a h1 h2 => not_lt.2 h1.2 h2.1
  rw [hsplit, lintegral_union measurableSet_Ioo hdisj]
  have z1 : ∫⁻ s in Ioc 0 y, ENNReal.ofReal (1 / s) * ENNReal.ofReal (Real.log (s / y) / (1 - y))
      = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0), lintegral_zero]
    intro s hs
    have : Real.log (s / y) ≤ 0 :=
      Real.log_nonpos (div_nonneg hs.1.le hy.1.le) ((div_le_one hy.1).2 hs.2)
    dsimp only
    rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg this hy1.le), mul_zero]
  rw [z1, zero_add]
  have e1 : ∀ s ∈ Ioo y 1, ENNReal.ofReal (1 / s) * ENNReal.ofReal (Real.log (s / y) / (1 - y))
      = ENNReal.ofReal (Real.log (s / y) / s / (1 - y)) := by
    intro s hs
    have : 0 < s := hy.1.trans hs.1
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioo e1, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hcont : ContinuousOn (fun s => Real.log (s / y) / s / (1 - y)) (uIcc y 1) := by
    rw [uIcc_of_le hy.2.le]
    intro s hs
    have hs0 : s ≠ 0 := (hy.1.trans_le hs.1).ne'
    have : s / y ≠ 0 := div_ne_zero hs0 hy.1.ne'
    have hyne : y ≠ 0 := hy.1.ne'
    have c1 : ContinuousAt (fun s : ℝ => s / y) s := continuousAt_id.div_const y
    have c2 : ContinuousAt (fun s : ℝ => Real.log (s / y)) s := c1.log this
    have c3 : ContinuousAt (fun s : ℝ => Real.log (s / y) / s) s := c2.div continuousAt_id hs0
    exact (c3.div_const _).continuousWithinAt
  have hI : IntegrableOn (fun s => Real.log (s / y) / s / (1 - y)) (Ioc y 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.2.le).1 hcont.intervalIntegrable
  rw [← ofReal_integral_eq_lintegral_ofReal hI]
  · rw [← intervalIntegral.integral_of_le hy.2.le]
    congr 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Real.log (s / y) ^ 2 / 2 / (1 - y)) _ hcont.intervalIntegrable]
    · rw [div_self hy.1.ne', Real.log_one, one_div, Real.log_inv]; ring
    · intro s hs
      rw [uIcc_of_le hy.2.le] at hs
      have hs0 : 0 < s := hy.1.trans_le hs.1
      have hd := ((((hasDerivAt_id' s).div_const y).log (div_pos hs0 hy.1).ne').pow 2).div_const 2
      have hd := hd.div_const (1 - y)
      convert hd using 1
      have := hy.1.ne'
      field_simp
      norm_num
      ring
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    have hs0 : 0 < s := hy.1.trans hs.1
    have : 0 ≤ Real.log (s / y) := Real.log_nonneg ((one_le_div hy.1).2 hs.1.le)
    simp only [Pi.zero_apply]; positivity

/-- `φ(x) = E (1 / total size)`, with values in `[0,∞]`. -/
noncomputable def Phi (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / s) * volume (below x s)

lemma lintegral_swap3 (g : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2) (μ ν ρ : Measure ℝ)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    ∫⁻ x, ∫⁻ s, ∫⁻ y, g x s y ∂ρ ∂ν ∂μ = ∫⁻ y, ∫⁻ s, ∫⁻ x, g x s y ∂μ ∂ν ∂ρ := by
  have m1 : Measurable fun q : (ℝ × ℝ) × ℝ => g q.1.1 q.1.2 q.2 :=
    hg.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2))
  have m2 : Measurable fun q : (ℝ × ℝ) × ℝ => g q.2 q.1.1 q.1.2 :=
    hg.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1, q.1.2))
  have n1 : Measurable (Function.uncurry fun x s => ∫⁻ y, g x s y ∂ρ) := m1.lintegral_prod_right'
  have n2 : Measurable (Function.uncurry fun s y => ∫⁻ x, g x s y ∂μ) := m2.lintegral_prod_right'
  rw [lintegral_lintegral_swap n1.aemeasurable]
  have h2 : ∀ s, ∫⁻ x, ∫⁻ y, g x s y ∂ρ ∂μ = ∫⁻ y, ∫⁻ x, g x s y ∂μ ∂ρ := fun s => by
    have m3 : Measurable (Function.uncurry fun x y => g x s y) :=
      hg.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.1, s, q.2))
    exact lintegral_lintegral_swap m3.aemeasurable
  simp_rw [h2]
  exact lintegral_lintegral_swap n2.aemeasurable

theorem lintegral_Phi : ∫⁻ x in Ioi (0 : ℝ), Phi x = ENNReal.ofReal zeta3 := by
  let R : Set (ℝ × ℝ × ℝ) := {q | q.2.2 < q.2.1 * Real.exp (-(q.1 * (1 - q.2.2)))}
  have hR : MeasurableSet R := measurableSet_lt (by fun_prop) (by fun_prop)
  let g : ℝ → ℝ → ℝ → ℝ≥0∞ := fun x s y => ENNReal.ofReal (1 / s) * R.indicator 1 (x, s, y)
  have hg : Measurable fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2 := by
    refine Measurable.mul (by fun_prop) (measurable_const.indicator hR)
  have h1 : ∀ x s, ENNReal.ofReal (1 / s) * volume (below x s)
      = ∫⁻ y in Ioo (0 : ℝ) 1, g x s y := by
    intro x s
    have hB : MeasurableSet {y : ℝ | y < s * Real.exp (-(x * (1 - y)))} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    simp only [g]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have : ∀ y, R.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (x, s, y)
        = {y : ℝ | y < s * Real.exp (-(x * (1 - y)))}.indicator 1 y := fun y => rfl
    simp_rw [this]
    rw [lintegral_indicator_one hB, Measure.restrict_apply hB, Set.inter_comm]
    rfl
  unfold Phi
  simp_rw [h1]
  rw [lintegral_swap3 g hg]
  rw [← lintegral_log_sq_div]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  rw [← lintegral_inner hy]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  simp only [g]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hB : MeasurableSet {x : ℝ | y < s * Real.exp (-(x * (1 - y)))} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have : ∀ x, R.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (x, s, y)
      = {x : ℝ | y < s * Real.exp (-(x * (1 - y)))}.indicator 1 x := fun x => rfl
  simp_rw [this]
  rw [lintegral_indicator_one hB, Measure.restrict_apply hB]
  have hset : {x : ℝ | y < s * Real.exp (-(x * (1 - y)))} ∩ Ioi 0
      = Ioo 0 (Real.log (s / y) / (1 - y)) := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_Ioi, mem_Ioo]
    rw [and_comm]
    refine and_congr_right fun _ => ?_
    rw [lt_div_iff₀ hy1, Real.lt_log_iff_exp_lt (div_pos hs.1 hy.1), lt_div_iff₀ hy.1,
      Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), mul_comm]
  rw [hset, Real.volume_Ioo, sub_zero]

end SpanningTree
