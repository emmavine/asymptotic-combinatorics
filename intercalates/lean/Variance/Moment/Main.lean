module

public import Variance.BlockUI.Main
public import Intercalates.TheoremNormal
public import Intercalates.TheoremMean

@[expose] public section

/-!
# From uniform square integrability to the second moment and the variance
-/

namespace Variance.Moment

open Finset Equiv Intercalates Filter MeasureTheory ProbabilityTheory
open Intercalates.Assembly (EU blockS bmain sum_blockS sum_bmain normX lawU integral_lawU tendsto_charFun_normX card_latin_ne)
open Variance.BlockUI (ovr ovr_nonneg EU_mono EU_add EU_mul)
open scoped Topology NNReal BoundedContinuousFunction

variable {n : ℕ}

theorem mean_eq (f : (Fin n → Perm (Fin n)) → ℝ) : mean n f = EU n f := by
  unfold mean EU; rw [smul_eq_mul, inv_mul_eq_div]

theorem EU_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Perm (Fin n)) → ℝ) :
    EU n (fun F => ∑ i ∈ s, f i F) = ∑ i ∈ s, EU n (f i) := by
  unfold EU; rw [sum_comm, smul_sum]

theorem ovr_anti {L L' : ℝ} (h : L ≤ L') (z : ℝ) : ovr L' z ≤ ovr L z := by
  unfold ovr
  split_ifs with a b b
  · exact le_rfl
  · exact absurd (h.trans_lt a) b
  · positivity
  · exact le_rfl

/-- The square of a sum above a level. -/
theorem ovr_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) (L : ℝ) :
    ovr L (∑ i ∈ s, w i) ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, ovr (L / s.card) (w i) := by
  have m0 : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have r0 : 0 ≤ ∑ i ∈ s, ovr (L / s.card) (w i) := sum_nonneg fun _ _ => ovr_nonneg _ _
  by_cases q : L < |∑ i ∈ s, w i|
  swap
  · unfold ovr at r0 ⊢
    rw [if_neg q]; positivity
  obtain ⟨p, hp, mx⟩ := s.exists_max_image (fun i => |w i|) hs
  have le : |∑ i ∈ s, w i| ≤ s.card * |w p| := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ mx).trans (le_of_eq ?_))
    rw [nsmul_eq_mul]
  have big : L / s.card < |w p| := by
    rw [div_lt_iff₀ m0]; linarith
  have one : ovr (L / s.card) (w p) = w p ^ 2 := if_pos big
  have e : ovr L (∑ i ∈ s, w i) = (∑ i ∈ s, w i) ^ 2 := if_pos q
  rw [e, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) le 2).trans ?_
  rw [mul_pow, sq_abs, ← one]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => ovr (L / s.card) (w i))
    (fun i _ => ovr_nonneg _ _) hp) (sq_nonneg _)

/-- The normalised number of intercalates, over the pairs of blocks. -/
theorem normX_eq {K : ℕ} (hK : 0 < K) (F : Fin n → Perm (Fin n)) : normX n F =
    ∑ p : Fin K × Fin K, if p.1 ≤ p.2 then ((blockS K F p.1 p.2 : ℝ) - bmain K n p.1 p.2) / n else 0 := by
  unfold normX
  rw [sum_blockS hK F, ← sum_bmain (n := n) hK, Fintype.sum_prod_type]
  push_cast
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- The number of intercalates is uniformly square integrable. -/
theorem normX_UI (h : BlockUI) {ε : ℝ} (hε : 0 < ε) : ∃ L : ℝ, ∀ L' ≥ L, ∀ᶠ n : ℕ in atTop,
    EU n (fun F => ovr L' (normX n F)) ≤ ε := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2001 ≤ K := ⟨2001, le_rfl⟩
  have nK : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  set I : Finset (Fin K × Fin K) := univ with hI
  have ne : I.Nonempty := univ_nonempty
  set m : ℝ := (I.card : ℝ) with hm
  have m0 : 0 < m := by rw [hm]; exact_mod_cast ne.card_pos
  have δ0 : 0 < ε / m ^ 3 := by positivity
  have each : ∀ p : Fin K × Fin K, ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, EU n (fun F => ovr L
      (if p.1 ≤ p.2 then ((blockS K F p.1 p.2 : ℝ) - bmain K n p.1 p.2) / n else 0)) ≤ ε / m ^ 3 := by
    intro p
    by_cases q : p.1 ≤ p.2
    · obtain ⟨L, hL⟩ := h K hK p.1 p.2 q (ε / m ^ 3) δ0
      refine ⟨L, hL.mono fun n hn => ?_⟩
      simp only [if_pos q]
      exact hn
    · refine ⟨0, Eventually.of_forall fun n => ?_⟩
      simp only [if_neg q]
      have z : (fun _ : Fin n → Perm (Fin n) => ovr 0 0) = fun _ => (0 : ℝ) := by
        funext F; unfold ovr; simp
      rw [z, Intercalates.Assembly.EU_const]; exact δ0.le
  choose L hL using each
  set B : ℝ := ∑ p ∈ I, |L p| with hB
  refine ⟨m * B, fun L' hL' => ?_⟩
  filter_upwards [eventually_all.2 hL] with n hn
  have lev : ∀ p, L p ≤ L' / m := by
    intro p
    have h1 : L p ≤ B := (le_abs_self _).trans (single_le_sum (f := fun p => |L p|) (fun _ _ => abs_nonneg _) (mem_univ p))
    rw [le_div_iff₀ m0]
    have := mul_le_mul_of_nonneg_right h1 m0.le
    linarith [mul_comm m B]
  have point : ∀ F : Fin n → Perm (Fin n), ovr L' (normX n F) ≤ m ^ 2 * ∑ p ∈ I, ovr (L p)
      (if p.1 ≤ p.2 then ((blockS K F p.1 p.2 : ℝ) - bmain K n p.1 p.2) / n else 0) := by
    intro F
    rw [normX_eq (show 0 < K by omega) F]
    refine (ovr_sum_le I ne _ L').trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact sum_le_sum fun p _ => ovr_anti (lev p) _
  refine (EU_mono point).trans ?_
  rw [EU_mul, EU_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun p _ => hn p) (sq_nonneg _)).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, ← hm]
  field_simp

/-! ## The Gaussian limit -/

/-- `x² ∧ L²`, bounded and continuous. -/
noncomputable def trunc (L : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => min (x ^ 2) (L ^ 2)) (by fun_prop) (L ^ 2) fun x => by
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_right _ _

theorem trunc_apply (L x : ℝ) : trunc L x = min (x ^ 2) (L ^ 2) := rfl

theorem sq_sub_trunc {L : ℝ} (L0 : 0 ≤ L) (x : ℝ) : 0 ≤ x ^ 2 - trunc L x ∧ x ^ 2 - trunc L x ≤ ovr L x := by
  rw [trunc_apply]
  refine ⟨sub_nonneg.2 (min_le_left _ _), ?_⟩
  unfold ovr
  split_ifs with h
  · have : 0 ≤ min (x ^ 2) (L ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
    linarith
  · have : x ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 h) 2
    rw [min_eq_left this, sub_self]

/-- The second moment of the limit. -/
theorem gauss_second : ∫ x, x ^ 2 ∂(gaussianReal 0 (1 / 4)) = 1 / 4 := by
  have v := variance_fun_id_gaussianReal (μ := 0) (v := (1 / 4 : ℝ≥0))
  rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at v
  rw [v]; push_cast; rfl

theorem gauss_trunc : Tendsto (fun N : ℕ => ∫ x, trunc N x ∂(gaussianReal 0 (1 / 4))) atTop (𝓝 (1 / 4)) := by
  rw [← gauss_second]
  have int : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (1 / 4)) :=
    (memLp_id_gaussianReal (μ := 0) (v := (1 / 4 : ℝ≥0)) 2).integrable_sq
  refine tendsto_integral_of_dominated_convergence (fun x => x ^ 2) (fun N => (trunc N).continuous.aestronglyMeasurable)
    int (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [trunc_apply, Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_left _ _
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    filter_upwards [eventually_ge_atTop N] with M hM
    have : |x| ≤ M := hN.trans (by exact_mod_cast hM)
    rw [trunc_apply, min_eq_left]
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- Convergence in distribution, in terms of bounded continuous functions. -/
theorem weak_conv (f : ℝ →ᵇ ℝ) : Tendsto (fun n => EU n fun F => f (normX n F)) atTop
    (𝓝 (∫ x, f x ∂(gaussianReal 0 (1 / 4)))) := by
  let _ : ∀ n : ℕ, MeasurableSpace (Fin n → Perm (Fin n)) := fun _ => ⊤
  have hmeas : ∀ n, Measurable (normX n) := fun n _ _ => trivial
  have h14 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by push_cast; rfl
  have hd : TendstoInDistribution (fun n => normX n) atTop (id : ℝ → ℝ) (fun n => lawU n) (gaussianReal 0 (1 / 4)) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun n => (hmeas n).aemeasurable) aemeasurable_id fun t => ?_
    have h1 := tendsto_charFun_normX (proposition12_of_results Intercalates.results) LatinSeq.theoremTVLinear t
    have h2 := Schedules.Limit.integral_exp_gaussian (1 / 4) t
    rw [h14] at h2
    rw [← h2] at h1
    have e1 : ∀ n, charFun ((lawU n).map (normX n)) t = ∫ F, Complex.exp (Complex.I * (t * normX n F : ℝ)) ∂(lawU n) := by
      intro n
      rw [charFun_apply_real, integral_map (hmeas n).aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; congr 1; push_cast; ring
    have e2 : charFun ((gaussianReal 0 (1 / 4)).map id) t =
        ∫ x, Complex.exp (Complex.I * (t * x : ℝ)) ∂(gaussianReal 0 (1 / 4)) := by
      rw [Measure.map_id, charFun_apply_real]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; congr 1; push_cast; ring
    simp only [e1, e2]
    exact h1
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hd.tendsto) f
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h
  refine h.congr fun n => ?_
  rw [integral_map (hmeas n).aemeasurable f.continuous.aestronglyMeasurable, integral_lawU]

/-! ## The two theorems -/

theorem stepMoment : StepMoment := by
  intro h
  have goal : Tendsto (fun n => EU n fun F => normX n F ^ 2) atTop (𝓝 (1 / 4)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨L, hL⟩ := normX_UI h (show 0 < ε / 4 by linarith)
    obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, L ≤ N ∧ |∫ x, trunc N x ∂(gaussianReal 0 (1 / 4)) - 1 / 4| < ε / 4 := by
      have a := (Metric.tendsto_nhds.1 gauss_trunc) (ε / 4) (by linarith)
      obtain ⟨M, hM⟩ := exists_nat_ge L
      obtain ⟨N, h1, h2⟩ := (a.and (eventually_ge_atTop M)).exists
      exact ⟨N, hM.trans (by exact_mod_cast h2), by rwa [Real.dist_eq] at h1⟩
    have w := (Metric.tendsto_nhds.1 (weak_conv (trunc N))) (ε / 4) (by linarith)
    filter_upwards [hL N hN1, w] with n u1 u2
    rw [Real.dist_eq] at u2 ⊢
    set E : ℝ := EU n fun F => trunc N (normX n F) with hE
    have s1 : E ≤ EU n fun F => normX n F ^ 2 := EU_mono fun F =>
      sub_nonneg.1 (sq_sub_trunc (Nat.cast_nonneg N) (normX n F)).1
    have s2 : (EU n fun F => normX n F ^ 2) ≤ E + EU n fun F => ovr N (normX n F) := by
      rw [hE, ← EU_add]
      exact EU_mono fun F => by linarith [(sq_sub_trunc (Nat.cast_nonneg N) (normX n F)).2]
    have b1 := abs_lt.1 u2
    have b2 := abs_lt.1 hN2
    rw [abs_lt]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  refine goal.congr fun n => ?_
  rw [mean_eq]
  rfl

theorem stepVariance : StepVariance := by
  intro h
  have m := Intercalates.theoremMean
  have key : ∀ᶠ n : ℕ in atTop, (mean n fun F => (((numIntercalates F : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 4) / n) ^ 2) -
      ((mean n (fun F => (numIntercalates F : ℝ)) - (n : ℝ) * ((n : ℝ) - 1) / 4) / n) ^ 2 = variance n / (n : ℝ) ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have c0 := card_latin_ne n
    set a : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 4 with ha
    set S : ℝ := ∑ F ∈ latinSquares n, (numIntercalates F : ℝ) with hS
    set Q : ℝ := ∑ F ∈ latinSquares n, (numIntercalates F : ℝ) ^ 2 with hQ
    set c : ℝ := ((latinSquares n).card : ℝ) with hc
    have sq : ∀ b : ℝ, ∑ F ∈ latinSquares n, ((numIntercalates F : ℝ) - b) ^ 2 = Q - 2 * b * S + c * b ^ 2 := by
      intro b
      have e : ∀ F : Fin n → Perm (Fin n), ((numIntercalates F : ℝ) - b) ^ 2 =
          (numIntercalates F : ℝ) ^ 2 - 2 * b * numIntercalates F + b ^ 2 := fun F => by ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      rfl
    unfold variance mean
    rw [← hS, ← hc, sq]
    have e2 : ∑ F ∈ latinSquares n, (((numIntercalates F : ℝ) - a) / n) ^ 2 = (Q - 2 * a * S + c * a ^ 2) / (n : ℝ) ^ 2 := by
      rw [← sq a, sum_div]
      exact sum_congr rfl fun F _ => div_pow _ _ _
    rw [e2]
    field_simp
    ring
  have lim := h.sub (m.pow 2)
  rw [show (1 / 4 : ℝ) - 0 ^ 2 = 1 / 4 by norm_num] at lim
  exact lim.congr' key

end Variance.Moment
