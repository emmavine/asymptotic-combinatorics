module

public import OneFactorizations.MiddleDegree.Far
public import OneFactorizations.GaussEstimate.Basic

@[expose] public section

/-!
# The central region: independent Gaussian angles
-/

namespace OneFactorizations.MiddleDegree

open Finset MeasureTheory ProbabilityTheory Real Filter
open scoped Classical Topology NNReal ENNReal

noncomputable section

variable {N : ℕ}

/-- The variance of one angle. -/
def vv (N : ℕ) : ℝ≥0 := (4 / ((N : ℝ) - 2)).toNNReal

def gm (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => gaussianReal 0 (vv N)

instance : IsProbabilityMeasure (gm N) := by unfold gm; infer_instance

lemma coe_vv (hN : 16 ≤ N) : (vv N : ℝ) = 4 / ((N : ℝ) - 2) := by
  have : (16 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.coe_toNNReal _ (div_nonneg (by norm_num) (by linarith))

lemma vv_ne (hN : 16 ≤ N) : vv N ≠ 0 := by
  have h : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have : (0 : ℝ) < vv N := by
    rw [coe_vv hN]
    exact div_pos (by norm_num) (by linarith)
  intro h0
  rw [h0] at this
  simp at this

/-! ## The Gaussian measure as a density -/

lemma gm_eq_withDensity (hN : 16 ≤ N) :
    gm N = (volume : Measure (Fin N → ℝ)).withDensity
      fun θ => ENNReal.ofReal (∏ j, gaussianPDFReal 0 (vv N) (θ j)) := by
  unfold gm
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hi : ∀ j : Fin N, Integrable (gaussianPDFReal 0 (vv N)) (volume.restrict (s j)) :=
    fun j => (integrable_gaussianPDFReal 0 (vv N)).restrict
  have hi' : Integrable (fun θ : Fin N → ℝ => ∏ j, gaussianPDFReal 0 (vv N) (θ j))
      (Measure.pi fun j => volume.restrict (s j)) :=
    Integrable.fintype_prod_dep (f := fun _ => gaussianPDFReal 0 (vv N)) hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
      (Eventually.of_forall fun θ => prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (f := fun _ => gaussianPDFReal 0 (vv N)),
    ENNReal.ofReal_prod_of_nonneg fun j _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _]
  exact prod_congr rfl fun j _ => (gaussianReal_apply_eq_integral 0 (vv_ne hN) (s j)).symm

lemma integral_gm (hN : 16 ≤ N) (f : (Fin N → ℝ) → ℂ) :
    ∫ θ, f θ ∂(gm N) = ∫ θ, ((∏ j, gaussianPDFReal 0 (vv N) (θ j) : ℝ) : ℂ) * f θ := by
  rw [gm_eq_withDensity hN,
    integral_withDensity_eq_integral_toReal_smul
      (by
        refine ENNReal.measurable_ofReal.comp ?_
        exact Finset.measurable_prod _ fun j _ =>
          (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _),
    Complex.real_smul]

lemma prod_pdf (hN : 16 ≤ N) (θ : Fin N → ℝ) :
    ∏ j, gaussianPDFReal 0 (vv N) (θ j) =
      (Zs N)⁻¹ * Real.exp (-(((N : ℝ) - 2) * ∑ j, θ j ^ 2) / 8) := by
  have h : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : ((N : ℝ) - 2) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) - 2 := by linarith
    exact this.ne'
  have e1 : √(2 * π * (vv N : ℝ)) = √(8 * π / ((N : ℝ) - 2)) := by
    rw [coe_vv hN]; congr 1; ring
  unfold gaussianPDFReal Zs
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, e1, inv_pow, ← Real.exp_sum]
  congr 2
  rw [mul_sum, ← sum_neg_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [coe_vv hN, sub_zero]
  field_simp
  ring

/-! ## Moments -/

lemma integral_std (m : ℕ) : ∫ x, x ^ m ∂(gaussianReal 0 1) = GaussEstimate.mom m := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • x ^ m =
      (√(2 * π))⁻¹ * (x ^ m * Real.exp (-(1 / 2) * x ^ 2)) := by
    intro x
    unfold gaussianPDFReal
    rw [smul_eq_mul, NNReal.coe_one, mul_one, mul_one, sub_zero,
      show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  simp only [e]
  rw [integral_const_mul, GaussEstimate.integral_moment, ← mul_assoc, inv_mul_cancel₀, one_mul]
  have := pi_pos
  positivity

lemma integral_pow_gauss (v : ℝ≥0) (r : ℕ) :
    ∫ x, x ^ (2 * r) ∂(gaussianReal 0 v) = (v : ℝ) ^ r * GaussEstimate.mom (2 * r) := by
  have h : (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt]
  rw [← h, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul, integral_std, pow_mul, Real.sq_sqrt v.coe_nonneg]

lemma memLp_coord (j : Fin N) (p : ℝ≥0) : MemLp (fun θ : Fin N → ℝ => θ j) p (gm N) := by
  have h := measurePreserving_eval (fun _ : Fin N => gaussianReal 0 (vv N)) j
  exact (memLp_id_gaussianReal (μ := 0) (v := vv N) p).comp_measurePreserving h

lemma integrable_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (n : ℕ) (hf : MemLp f n μ) :
    Integrable (fun ω => f ω ^ n) μ := by
  refine hf.integrable_norm_pow'.mono' (hf.aestronglyMeasurable.pow n)
    (Eventually.of_forall fun ω => ?_)
  rw [norm_pow]

lemma integrable_coord_pow (j : Fin N) (n : ℕ) :
    Integrable (fun θ : Fin N → ℝ => θ j ^ n) (gm N) :=
  integrable_pow_of_memLp n (by exact_mod_cast memLp_coord j n)

lemma integrable_pair_pow (a b : Fin N) (n : ℕ) :
    Integrable (fun θ : Fin N → ℝ => (θ a + θ b) ^ n) (gm N) :=
  integrable_pow_of_memLp n (by exact_mod_cast (memLp_coord a n).add (memLp_coord b n))

lemma integral_coord_pow (j : Fin N) (r : ℕ) :
    ∫ θ, θ j ^ (2 * r) ∂(gm N) = (vv N : ℝ) ^ r * GaussEstimate.mom (2 * r) := by
  rw [← integral_pow_gauss]
  have h := measurePreserving_eval (fun _ : Fin N => gaussianReal 0 (vv N)) j
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable (by fun_prop)]
  rfl

lemma iIndep_coord : iIndepFun (fun (i : Fin N) (θ : Fin N → ℝ) => θ i) (gm N) :=
  iIndepFun_pi (X := fun _ : Fin N => (id : ℝ → ℝ)) fun _ => aemeasurable_id

lemma map_coord (j : Fin N) : (gm N).map (fun θ => θ j) = gaussianReal 0 (vv N) :=
  (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 (vv N)) j).map_eq

lemma map_pair {a b : Fin N} (hab : a ≠ b) :
    (gm N).map (fun θ => θ a + θ b) = gaussianReal 0 (vv N + vv N) := by
  have h := gaussianReal_add_gaussianReal_of_indepFun (iIndep_coord.indepFun hab)
    (⟨(measurable_pi_apply a).aemeasurable, map_coord a⟩ : HasLaw _ _ _)
    (⟨(measurable_pi_apply b).aemeasurable, map_coord b⟩ : HasLaw _ _ _)
  rw [add_zero] at h
  exact h

lemma integral_pair_pow {a b : Fin N} (hab : a ≠ b) (r : ℕ) :
    ∫ θ, (θ a + θ b) ^ (2 * r) ∂(gm N) =
      (2 * (vv N : ℝ)) ^ r * GaussEstimate.mom (2 * r) := by
  have e : (2 * (vv N : ℝ)) = ((vv N + vv N : ℝ≥0) : ℝ) := by push_cast; ring
  rw [e, ← integral_pow_gauss, ← map_pair hab, integral_map (by fun_prop) (by fun_prop)]

lemma mom4 : GaussEstimate.mom 4 = 3 := by
  unfold GaussEstimate.mom
  rw [if_pos (by decide)]
  norm_num [Nat.doubleFactorial]

lemma mom6 : GaussEstimate.mom 6 = 15 := by
  unfold GaussEstimate.mom
  rw [if_pos (by decide)]
  norm_num [Nat.doubleFactorial]

lemma mom8 : GaussEstimate.mom 8 = 105 := by
  unfold GaussEstimate.mom
  rw [if_pos (by decide)]
  norm_num [Nat.doubleFactorial]

lemma pairs_ne {p : Fin N × Fin N} (hp : p ∈ pairs N) : p.1 ≠ p.2 := by
  simp only [pairs, mem_filter, mem_univ, true_and] at hp
  exact hp.ne

/-! ## Concentration of the quartic term -/

def tq (p : Fin N × Fin N) (θ : Fin N → ℝ) : ℝ := (θ p.1 + θ p.2) ^ 4

def Tq (θ : Fin N → ℝ) : ℝ := (∑ p ∈ pairs N, tq p θ) / 192

lemma memLp_tq (p : Fin N × Fin N) : MemLp (tq p) 2 (gm N) := by
  rw [memLp_two_iff_integrable_sq (by unfold tq; fun_prop)]
  have := integrable_pair_pow p.1 p.2 8
  refine this.congr (Eventually.of_forall fun θ => ?_)
  unfold tq; ring

lemma integral_tq {p : Fin N × Fin N} (hp : p ∈ pairs N) :
    ∫ θ, tq p θ ∂(gm N) = 12 * (vv N : ℝ) ^ 2 := by
  have h := integral_pair_pow (pairs_ne hp) 2
  rw [show 2 * 2 = 4 by norm_num, mom4] at h
  unfold tq
  rw [h]; ring

lemma integral_tq_sq {p : Fin N × Fin N} (hp : p ∈ pairs N) :
    ∫ θ, tq p θ ^ 2 ∂(gm N) = 1680 * (vv N : ℝ) ^ 4 := by
  have h := integral_pair_pow (pairs_ne hp) 4
  rw [show 2 * 4 = 8 by norm_num, mom8] at h
  have e : ∀ θ : Fin N → ℝ, tq p θ ^ 2 = (θ p.1 + θ p.2) ^ 8 := by intro θ; unfold tq; ring
  simp only [e]
  rw [h]; ring

/-- Two pairs sharing no index. -/
def Sep (p q : Fin N × Fin N) : Prop := p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

lemma cov_sep {p q : Fin N × Fin N} (h : Sep p q) : cov[tq p, tq q; gm N] = 0 := by
  have hi := iIndep_coord.indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
    p.1 p.2 q.1 q.2 h.1 h.2.1 h.2.2.1 h.2.2.2
  have hm : Measurable fun x : ℝ × ℝ => (x.1 + x.2) ^ 4 := by fun_prop
  exact (hi.comp hm hm).covariance_eq_zero (memLp_tq p) (memLp_tq q)

lemma cov_le {p q : Fin N × Fin N} (hp : p ∈ pairs N) (hq : q ∈ pairs N) :
    cov[tq p, tq q; gm N] ≤ 1680 * (vv N : ℝ) ^ 4 := by
  rw [covariance_eq_sub (memLp_tq p) (memLp_tq q)]
  have h0 : ∀ r : Fin N × Fin N, 0 ≤ ∫ θ, tq r θ ∂(gm N) := fun r =>
    integral_nonneg fun θ => by
      simp only [Pi.zero_apply, tq]; positivity
  have h1 := mul_nonneg (h0 p) (h0 q)
  have i1 := (memLp_tq p).integrable_sq
  have i2 := (memLp_tq q).integrable_sq
  have h2 : ∫ θ, (tq p * tq q) θ ∂(gm N) ≤ ∫ θ, (tq p θ ^ 2 + tq q θ ^ 2) / 2 ∂(gm N) := by
    refine integral_mono ((memLp_tq p).integrable_mul (memLp_tq q))
      ((i1.add i2).div_const 2) fun θ => ?_
    simp only [Pi.mul_apply]
    nlinarith [sq_nonneg (tq p θ - tq q θ)]
  rw [integral_div, integral_add i1 i2, integral_tq_sq hp, integral_tq_sq hq] at h2
  linarith

lemma card_not_sep (p : Fin N × Fin N) :
    ((pairs N).filter fun q => ¬ Sep p q).card ≤ 4 * N := by
  have h : ((pairs N).filter fun q => ¬ Sep p q) ⊆
      (({p.1, p.2} : Finset (Fin N)) ×ˢ univ) ∪ (univ ×ˢ ({p.1, p.2} : Finset (Fin N))) := by
    intro q hq
    rw [mem_filter] at hq
    simp only [mem_union, mem_product, mem_insert, mem_singleton, mem_univ, and_true, true_and]
    by_contra hc
    push Not at hc
    exact hq.2 ⟨Ne.symm hc.1.1, Ne.symm hc.2.1, Ne.symm hc.1.2, Ne.symm hc.2.2⟩
  have h2 : ({p.1, p.2} : Finset (Fin N)).card ≤ 2 := card_le_two
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product, card_univ, Fintype.card_fin]
  have h3 := Nat.mul_le_mul_right N h2
  have h4 := Nat.mul_le_mul_left N h2
  omega

lemma card_pairs_le : (pairs N).card ≤ N * N := by
  refine (card_filter_le _ _).trans ?_
  simp

lemma variance_Tq_le :
    Var[Tq; gm N] ≤ 4 * (N : ℝ) ^ 3 * (1680 * (vv N : ℝ) ^ 4) / 192 ^ 2 := by
  have e : (Tq : (Fin N → ℝ) → ℝ) = fun θ => (192 : ℝ)⁻¹ * (∑ p ∈ pairs N, tq p) θ := by
    funext θ
    unfold Tq
    rw [Finset.sum_apply, div_eq_inv_mul]
  have h1 : Var[∑ p ∈ pairs N, tq p; gm N] ≤ 4 * (N : ℝ) ^ 3 * (1680 * (vv N : ℝ) ^ 4) := by
    rw [variance_sum' fun p _ => memLp_tq p]
    set c : ℝ := 1680 * (vv N : ℝ) ^ 4 with hc
    have hc0 : 0 ≤ c := by positivity
    have h2 : ∀ p ∈ pairs N, ∑ q ∈ pairs N, cov[tq p, tq q; gm N] ≤ (4 * N : ℕ) * c := by
      intro p hp
      have h3 : ∑ q ∈ pairs N, cov[tq p, tq q; gm N] ≤
          ∑ q ∈ pairs N, if ¬ Sep p q then c else 0 := by
        refine sum_le_sum fun q hq => ?_
        by_cases h : Sep p q
        · rw [cov_sep h, if_neg (not_not.2 h)]
        · rw [if_pos h]
          exact cov_le hp hq
      rw [← sum_filter, sum_const, nsmul_eq_mul] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_not_sep p) hc0)
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h4 : ((pairs N).card : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast card_pairs_le
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
    push_cast; ring
  rw [e, variance_const_mul, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left h1 (by positivity) |>.trans (le_of_eq ?_)
  norm_num

lemma memLp_Tq : MemLp (Tq (N := N)) 2 (gm N) := by
  have h : MemLp (fun θ => ∑ p ∈ pairs N, tq p θ) 2 (gm N) :=
    memLp_finsetSum (pairs N) fun p _ => memLp_tq p
  have e : (Tq : (Fin N → ℝ) → ℝ) = fun θ => (192 : ℝ)⁻¹ * ∑ p ∈ pairs N, tq p θ := by
    funext θ
    unfold Tq
    rw [div_eq_inv_mul]
  rw [e]
  exact h.const_mul _

lemma integral_Tq :
    ∫ θ, Tq θ ∂(gm N) = (N.choose 2 : ℝ) * (12 * (vv N : ℝ) ^ 2) / 192 := by
  unfold Tq
  rw [integral_div, integral_finsetSum _ fun p _ => (memLp_tq p).integrable (by norm_num),
    sum_congr rfl fun p hp => integral_tq hp, sum_const, card_pairs, nsmul_eq_mul]

lemma integral_abs_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    ∫ ω, |Y ω - ∫ x, Y x ∂μ| ∂μ ≤ √(Var[Y; μ]) := by
  set Z : Ω → ℝ := fun ω => |Y ω - ∫ x, Y x ∂μ| with hZ
  have hm : MemLp Z 2 μ := (hY.sub (memLp_const _)).abs
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := variance_nonneg Z μ
  rw [variance_eq_sub hm] at h1
  have h2 : ∫ ω, (Z ^ 2) ω ∂μ = Var[Y; μ] := by
    rw [variance_eq_integral hY.aestronglyMeasurable.aemeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Pi.pow_apply, hZ, sq_abs]
  linarith

/-- The bound on `E |T - 1/2|`. -/
def bT (N : ℕ) : ℝ :=
  |(N.choose 2 : ℝ) * (12 * (vv N : ℝ) ^ 2) / 192 - 1 / 2| +
    √(4 * (N : ℝ) ^ 3 * (1680 * (vv N : ℝ) ^ 4) / 192 ^ 2)

lemma integral_Tq_half : ∫ θ, |Tq θ - 1 / 2| ∂(gm N) ≤ bT N := by
  have h1 := integral_abs_le_sqrt (memLp_Tq (N := N))
  have i : Integrable (fun θ => |Tq θ - ∫ x, Tq x ∂(gm N)|) (gm N) :=
    ((memLp_Tq.integrable (by norm_num)).sub (integrable_const _)).abs
  have h2 : ∫ θ, |Tq θ - 1 / 2| ∂(gm N) ≤
      ∫ θ, (|Tq θ - ∫ x, Tq x ∂(gm N)| + |(∫ x, Tq x ∂(gm N)) - 1 / 2|) ∂(gm N) := by
    refine integral_mono ((memLp_Tq.integrable (by norm_num)).sub (integrable_const _)).abs
      (i.add (integrable_const _)) fun θ => ?_
    exact abs_sub_le _ _ _
  rw [integral_add i (integrable_const _), integral_const, probReal_univ, one_smul] at h2
  have h3 := h1.trans (Real.sqrt_le_sqrt (variance_Tq_le (N := N)))
  rw [integral_Tq] at h2 h3
  unfold bT
  linarith

end

end OneFactorizations.MiddleDegree
