module

public import BoundedDegree.Local.Core.Defs
public import BoundedDegree.Local.Cumulants.LocalPoly

@[expose] public section

/-!
# `BoundaryCore` from the pieces Z, P, V, I, K
-/

namespace BoundedDegree.Local.Core

open Finset Complex MeasureTheory Filter BoundedDegree BoundedDegree.Local BoundedDegree.Local.Boundary
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ}

private lemma gauss_line {N : ℕ} (hN : 0 < N) (s : ℂ) :
    (Real.sqrt (N / (2 * π)) : ℂ) * ∫ x : ℝ, (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * exp (x * s)
      = exp (s ^ 2 / (2 * N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ∀ x : ℝ, (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * exp (x * s)
      = exp ((-(N : ℂ) / 2) * (x : ℂ) ^ 2 + s * x + 0) := by
    intro x
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hb : (-(N : ℂ) / 2).re < 0 := by
    rw [show (-(N : ℂ) / 2) = ((-(N : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    linarith
  simp only [e]
  rw [integral_cexp_quadratic hb]
  have h1 : (π : ℂ) / -(-(N : ℂ) / 2) = ((2 * π / N : ℝ) : ℂ) := by
    push_cast; field_simp
  have h2 : (0 : ℝ) ≤ 2 * π / N := by positivity
  have h3 : (((2 * π / N : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * π / N) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h2]; norm_num
  have h4 : Real.sqrt (N / (2 * π)) * Real.sqrt (2 * π / N) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (N : ℝ) / (2 * π) * (2 * π / N) = 1 by field_simp, Real.sqrt_one]
  rw [h1, h3, ← mul_assoc, ← Complex.ofReal_mul, h4, Complex.ofReal_one, one_mul]
  congr 1
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

/-- The integrability and the value of the `x`-integral, for per-site densities. -/
lemma WS_univ (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) {j a : ℕ} (hN : 0 < N) (hp2 : (a : ℝ) / j < 1 / 2)
    (d : Fin N → ℝ → ℂ) (cd : ∀ v, Continuous (d v)) :
    Integrable (fun x : ℝ => (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * WS G S j a d 1 x) ∧
      (Real.sqrt (N / (2 * π)) : ℂ) * ∫ x in Set.univ, (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * WS G S j a d 1 x
        = ∫ φ, (∏ v, d v (φ v)) * ∏ e ∈ (GC G S).edgeFinset, (1 + edgeW (xiS S j a φ) e / j)
            ∂(Measure.pi fun _ => arc) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set s : (Fin N → ℝ) → ℂ := fun φ => ∑ v, xiS S j a φ v with hs
  set R : (Fin N → ℝ) → ℂ := fun φ => (∏ v, d v (φ v))
    * exp (-(1 / (2 * N)) * s φ ^ 2) * ∏ e ∈ (GC G S).edgeFinset, (1 + edgeW (xiS S j a φ) e / j) with hR
  set F : ℝ → (Fin N → ℝ) → ℂ := fun x φ =>
    (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * exp (x * s φ) * R φ with hF
  have hFW : ∀ (x : ℝ), (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * WS G S j a d 1 x
      = ∫ φ, F x φ ∂(Measure.pi fun _ => arc) := by
    intro x
    rw [WS, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have e2 : exp ((x : ℂ) * s φ - 1 / (2 * N) * s φ ^ 2)
        = exp (x * s φ) * exp (-(1 / (2 * N)) * s φ ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [hF, hR, WSf, one_mul]
    simp only [hs] at e2 ⊢
    rw [e2]; ring
  have cX : ∀ v : Fin N, Continuous fun φ : Fin N → ℝ => xiS S j a φ v := by
    intro v
    unfold xiS
    split_ifs
    · exact continuous_const
    · exact (continuous_xi hp2).comp (continuous_apply v)
  have cs : Continuous s := continuous_finsetSum _ fun v _ => cX v
  have cR : Continuous R := by
    refine (Continuous.mul (continuous_finsetProd _ fun v _ =>
      (cd v).comp (continuous_apply v)) (Complex.continuous_exp.comp
        (continuous_const.mul (cs.pow 2)))).mul (continuous_finsetProd _ fun e _ => ?_)
    refine continuous_const.add (Continuous.div_const ?_ _)
    unfold edgeW
    refine continuous_finsetProd _ fun v _ => ?_
    split_ifs
    · exact cX v
    · exact continuous_const
  have cF : Continuous (Function.uncurry F) := by
    refine Continuous.mul (Continuous.mul ?_ ?_) (cR.comp continuous_snd)
    · exact Complex.continuous_ofReal.comp (by fun_prop)
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul (cs.comp continuous_snd))
  -- bounds on the compact torus
  set K : Set (Fin N → ℝ) := Set.univ.pi fun _ => Set.Icc 0 (2 * π) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn cs.continuousOn
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn cR.continuousOn
  have hae : ∀ᵐ φ ∂(Measure.pi fun _ : Fin N => arc), φ ∈ K := by
    have : ∀ᵐ x ∂arc, x ∈ Set.Icc 0 (2 * π) := by
      unfold arc
      exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => Set.Ioc_subset_Icc_self hx
    have h := Filter.eventually_all.2 fun i : Fin N =>
      (MeasureTheory.Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => arc) (i := i)).eventually this
    exact h.mono fun φ hφ => Set.mem_univ_pi.2 hφ
  have hint : Integrable (Function.uncurry F) (volume.prod (Measure.pi fun _ => arc)) := by
    have hg := ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < N / 4)).const_mul
      (Real.exp (M ^ 2 / N) * |B|)).mul_prod
        (integrable_const (1 : ℝ) (μ := Measure.pi fun _ : Fin N => arc))
    refine hg.mono' cF.aestronglyMeasurable ?_
    have : ∀ᵐ p : ℝ × (Fin N → ℝ) ∂(volume.prod (Measure.pi fun _ => arc)), p.2 ∈ K :=
      Measure.quasiMeasurePreserving_snd.ae hae
    refine this.mono fun p hp => ?_
    have h1 : ‖s p.2‖ ≤ M := hM _ hp
    have h2 : ‖R p.2‖ ≤ |B| := (hB _ hp).trans (le_abs_self _)
    have h3 : ‖exp ((p.1 : ℂ) * s p.2)‖ ≤ Real.exp (|p.1| * M) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h4 : -((N : ℝ) * p.1 ^ 2 / 2) + |p.1| * M ≤ M ^ 2 / N + -((N : ℝ) / 4) * p.1 ^ 2 := by
      have : 0 ≤ ((N : ℝ) * |p.1| - 2 * M) ^ 2 / (4 * N) := by positivity
      have e : ((N : ℝ) * |p.1| - 2 * M) ^ 2 / (4 * N) = N * p.1 ^ 2 / 4 - |p.1| * M + M ^ 2 / N := by
        rw [← sq_abs p.1]; field_simp; ring
      linarith
    change ‖(Real.exp (-(N * p.1 ^ 2 / 2)) : ℂ) * exp (p.1 * s p.2) * R p.2‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_one, mul_right_comm (Real.exp (M ^ 2 / N))]
    refine mul_le_mul ?_ h2 (norm_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 h4
  refine ⟨?_, ?_⟩
  · exact hint.integral_prod_left.congr (Eventually.of_forall fun x => (hFW x).symm)
  · rw [setIntegral_univ]
    simp only [hFW]
    rw [integral_integral_swap hint, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have h : ∫ x : ℝ, F x φ = (∫ x : ℝ, (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * exp (x * s φ)) * R φ := by
      simp only [hF]
      exact integral_mul_const _ _
    simp only
    rw [h, ← mul_assoc, gauss_line hN]
    have e : exp (s φ ^ 2 / (2 * N)) * exp (-(1 / (2 * N)) * s φ ^ 2) = 1 := by
      rw [← Complex.exp_add,
        show s φ ^ 2 / (2 * N) + -(1 / (2 * N)) * s φ ^ 2 = 0 by ring, Complex.exp_zero]
    simp only [hR]
    linear_combination ((∏ v, d v (φ v))
      * ∏ e ∈ (GC G S).edgeFinset, (1 + edgeW (xiS S j a φ) e / j)) * e
lemma truncationW (L : ℕ) (W : ℂ → ℂ) {F : ℂ → ℂ} {r C : ℝ}
    (hr : 2 ≤ r) (hdc : DiffContOnCl ℂ F (Metric.ball 0 r)) (h0 : F 0 = 0)
    (hF : ∀ t ∈ Metric.closedBall (0 : ℂ) r, exp (F t) = W t ∧ ‖F t‖ ≤ C) :
    ‖F 1 - ∑ n ∈ range L,
        iteratedDeriv (n + 1) (fun t => log (W t)) 0 / ((n + 1).factorial : ℂ)‖
      ≤ 2 * C * (r⁻¹) ^ (L + 1) := by
  have hr0 : 0 < r := by linarith
  have hC : 0 ≤ C := (norm_nonneg _).trans (hF 0 (Metric.mem_closedBall_self hr0.le)).2
  have hcont : ContinuousAt F 0 :=
    hdc.differentiableOn.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr0)
  have heq : (fun t => log (W t)) =ᶠ[𝓝 0] F := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖F t‖ < 1 := by
      have := Metric.continuousAt_iff.1 hcont 1 one_pos
      obtain ⟨δ, hδ, h⟩ := this
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with t ht
      have := h ht
      rwa [h0, dist_zero_right] at this
    filter_upwards [h1, Metric.closedBall_mem_nhds (0 : ℂ) hr0] with t ht htr
    have him : |(F t).im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) ht
    rw [abs_lt] at him
    have hpi := Real.pi_gt_three
    rw [← (hF t htr).1, Complex.log_exp (by linarith [him.1]) (by linarith [him.2])]
  have hco : ∀ n : ℕ, iteratedDeriv n (fun t => log (W t)) 0 = iteratedDeriv n F 0 :=
    fun n => heq.iteratedDeriv_eq n
  simp only [hco]
  set T : ℕ → ℂ := fun n => iteratedDeriv n F 0 / (n.factorial : ℂ) with hT
  have hsum : HasSum T (F 1) := by
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith
    have := Complex.hasSum_taylorSeries_on_ball hdc.differentiableOn h1
    refine this.congr_fun fun n => ?_
    simp [hT, div_eq_inv_mul]
  have hbound : ∀ n, ‖T n‖ ≤ C * (r⁻¹) ^ n := by
    intro n
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr0 hdc
      (fun z hz => (hF z (Metric.sphere_subset_closedBall hz)).2)
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    simp only [hT]
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hf]
    refine this.trans (le_of_eq ?_)
    rw [inv_pow]; ring
  have h00 : T 0 = 0 := by simp [hT, h0]
  have htail : HasSum (fun n => T (n + (L + 1))) (F 1 - ∑ n ∈ range (L + 1), T n) :=
    (hasSum_nat_add_iff' (L + 1)).2 hsum
  have hsplit : ∑ n ∈ range (L + 1), T n = ∑ n ∈ range L, T (n + 1) := by
    rw [sum_range_succ', h00, add_zero]
  rw [hsplit] at htail
  have hq0 : (0 : ℝ) ≤ r⁻¹ := by positivity
  have hq : r⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hr
  have hg : HasSum (fun n => C * (r⁻¹) ^ (L + 1) * (r⁻¹) ^ n)
      (C * (r⁻¹) ^ (L + 1) * (1 - r⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have := tsum_of_norm_bounded hg (f := fun n => T (n + (L + 1))) fun n => by
    refine (hbound _).trans (le_of_eq ?_)
    rw [pow_add]; ring
  rw [htail.tsum_eq] at this
  refine this.trans ?_
  have h2 : (1 - r⁻¹)⁻¹ ≤ 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 : ℝ) / 2 ≤ 1 - r⁻¹)
    simpa using this
  calc C * (r⁻¹) ^ (L + 1) * (1 - r⁻¹)⁻¹ ≤ C * (r⁻¹) ^ (L + 1) * 2 :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (pow_nonneg hq0 _))
    _ = _ := by ring

/-! ## The deduction -/

lemma GC_degree (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) {j : ℕ} (hG : IsRegular G j) (v : Fin N) :
    (GC G S).degree v = if v ∈ S then 0 else j - rdeg G S v := by
  have h1 : (GC G S).neighborFinset v = if v ∈ S then ∅ else (G.neighborFinset v) \ S := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    split_ifs with hv
    · simp only [notMem_empty, iff_false]
      exact fun h => h.2.1 hv
    · rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hv, h.2⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h1]
  split_ifs with hv
  · rfl
  have hd : (G.neighborFinset v).card = j := by
    have := hG v
    rwa [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at this
  have h2 : rdeg G S v = (G.neighborFinset v ∩ S).card := by
    unfold rdeg
    congr 1
    ext w
    simp [and_comm]
  have h3 := card_sdiff_add_card_inter (G.neighborFinset v) S
  omega

lemma continuous_dens' {p : ℝ} {d h : ℕ} (hp : 0 ≤ p) (hp2 : p < 1 / 2) : Continuous (dens p d h) := by
  unfold dens
  refine Continuous.div_const (Continuous.mul ?_ ((continuous_circ.inv₀ circ_ne_zero).pow _)) _
  exact (by unfold denom; exact continuous_const.add (continuous_const.mul continuous_circ) :
    Continuous fun φ => denom p (circ φ)).pow _

/-- `core / ∏ θ = J_C(ℝ)`. -/
lemma core_eq (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) {j a : ℕ} (hN : 0 < N) (hG : IsRegular G j)
    (ha : 0 < a) (haj : 2 * a < j) (l : Fin N → ℕ) :
    ((core G S (a / j) (fun v => if v ∈ S then 0 else a - l v)
        / ∏ v ∈ Sᶜ, theta (a / j) (j - rdeg G S v) (a - l v) : ℝ) : ℂ) = JS G S j a l Set.univ := by
  have hj : 0 < j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set p : ℝ := a / j with hp
  have p0 : 0 ≤ p := by positivity
  have p2 : p < 1 / 2 := by
    rw [hp, div_lt_iff₀ hj0]
    have : (2 : ℝ) * a < j := by exact_mod_cast haj
    linarith
  have cd : ∀ v, Continuous (dB G S j a l v) := by
    intro v
    unfold dB
    split_ifs <;> exact continuous_dens' p0 p2
  unfold JS
  rw [(WS_univ G S hN p2 _ cd).2]
  set h : Fin N → ℕ := fun v => if v ∈ S then 0 else a - l v with hh
  have key := integral_local (GC G S) p0 p2 (j := j) (by omega) h
  have e1 : ∀ φ : Fin N → ℝ, (∏ v, dB G S j a l v (φ v))
      = ∏ v, dens p ((GC G S).degree v) (h v) (φ v) := by
    intro φ
    refine prod_congr rfl fun v _ => ?_
    rw [GC_degree G S hG]
    simp only [dB, hh, ← hp]
    split_ifs <;> rfl
  have e2 : ∀ φ : Fin N → ℝ, (∏ e ∈ (GC G S).edgeFinset, (1 + edgeW (xiS S j a φ) e / j))
      = ∏ e ∈ (GC G S).edgeFinset, (1 + edgeW (fun v => xi p j (circ (φ v))) e / j) := by
    intro φ
    refine prod_congr rfl fun e he => ?_
    congr 2
    unfold edgeW
    refine prod_congr rfl fun v _ => ?_
    split_ifs with hv
    · have hvS : v ∉ S := by
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact he.2.1
          · exact he.2.2
      simp [xiS, hvS, hp]
    · rfl
  simp only [e1, e2]
  rw [key]
  have e3 : ∏ v, theta p ((GC G S).degree v) (h v)
      = ∏ v ∈ Sᶜ, theta p (j - rdeg G S v) (a - l v) := by
    rw [← prod_subset (subset_univ Sᶜ)]
    · refine prod_congr rfl fun v hv => ?_
      rw [mem_compl] at hv
      rw [GC_degree G S hG]
      simp [hh, hv]
    · intro v _ hv
      rw [mem_compl, not_not] at hv
      rw [GC_degree G S hG]
      simp [hh, hv, theta]
  rw [← Complex.ofReal_prod, e3]
  unfold core
  push_cast
  rfl

/-- The truncation error is below `N⁻⁴`. -/
lemma ev_trunc (L Δ : ℕ) (hL : 2000 < tau0 * (L + 1)) (K B : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
      0 < N ∧ 2 * a < j ∧ B ≤ j ∧ 2 ≤ (j : ℝ) ^ tau0 ∧
      2 * (K * N) * (((j : ℝ) ^ tau0)⁻¹) ^ (L + 1) ≤ ((N : ℝ) ^ 4)⁻¹ := by
  have ht : (0 : ℝ) < tau0 := by unfold tau0; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ≥ M, 2 ≤ x ^ tau0 :=
    eventually_atTop.1 ((tendsto_rpow_atTop ht).eventually_ge_atTop 2)
  obtain ⟨N1, h1⟩ := bN_large (max B (max M (max (2 ^ 200) (max (2 * |K|) (2 * (Δ : ℝ) + 1)))))
  refine ⟨max N1 1, fun N hN j a hR => ?_⟩
  obtain ⟨hbj, hjN, ha1, haΔ, -, -⟩ := hR
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hj := h1 N (le_trans (le_max_left _ _) hN) j hbj
  simp only [max_le_iff] at hj
  obtain ⟨hjB, hjM, hj200, hjK, hjΔ⟩ := hj
  have haj : 2 * a < j := by
    have : (2 : ℝ) * a < j := by
      have : (a : ℝ) ≤ Δ := by exact_mod_cast haΔ
      linarith
    exact_mod_cast this
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hNj : (N : ℝ) ≤ (j : ℝ) ^ 201 := by
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 200) < (j : ℝ) + 1 := by
      refine lt_of_lt_of_le (Nat.lt_floor_add_one _) ?_
      have : bN N ≤ j := hbj
      unfold bN at this
      exact_mod_cast Nat.add_le_add_right this 1
    have h4 : (N : ℝ) ≤ ((j : ℝ) + 1) ^ 200 := by
      have h6 : ((N : ℝ) ^ ((1 : ℝ) / 200)) ^ 200 = N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
      calc (N : ℝ) = ((N : ℝ) ^ ((1 : ℝ) / 200)) ^ 200 := h6.symm
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) h3.le 200
    calc (N : ℝ) ≤ ((j : ℝ) + 1) ^ 200 := h4
      _ ≤ (2 * (j : ℝ)) ^ 200 := pow_le_pow_left₀ (by positivity) (by linarith) 200
      _ = 2 ^ 200 * (j : ℝ) ^ 200 := mul_pow _ _ _
      _ ≤ (j : ℝ) * (j : ℝ) ^ 200 := mul_le_mul_of_nonneg_right hj200 (by positivity)
      _ = (j : ℝ) ^ 201 := (pow_succ' _ 200).symm
  refine ⟨by omega, haj, hjB, hM _ hjM, ?_⟩
  obtain ⟨n, hn, hn1⟩ : ∃ n : ℕ, (n : ℝ) = 2000 ∧ 1207 ≤ n := ⟨2000, by norm_num, by norm_num⟩
  have hpow : (((j : ℝ) ^ tau0)⁻¹) ^ (L + 1) ≤ ((j : ℝ) ^ n)⁻¹ := by
    rw [inv_pow, ← Real.rpow_natCast ((j : ℝ) ^ tau0), ← Real.rpow_mul hj0.le]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.rpow_natCast (j : ℝ) n]
    refine Real.rpow_le_rpow_of_exponent_le hj1 ?_
    rw [hn]; push_cast; linarith
  have key : 2 * |K| * (N : ℝ) ^ 5 ≤ (j : ℝ) ^ n := by
    calc 2 * |K| * (N : ℝ) ^ 5 ≤ (j : ℝ) * ((j : ℝ) ^ 201) ^ 5 :=
          mul_le_mul hjK (pow_le_pow_left₀ hN0.le hNj 5) (by positivity) hj0.le
      _ = (j : ℝ) ^ 1006 := by rw [← pow_mul, ← pow_succ']
      _ ≤ (j : ℝ) ^ n := pow_le_pow_right₀ hj1 (by omega)
  have hK : 2 * (K * N) ≤ 2 * |K| * N := by
    have := mul_le_mul_of_nonneg_right (le_abs_self K) hN0.le
    linarith
  refine (mul_le_mul hK hpow (by positivity) (by positivity)).trans ?_
  have hjn : (0 : ℝ) < (j : ℝ) ^ n := pow_pos hj0 n
  have hN4 : (0 : ℝ) < (N : ℝ) ^ 4 := pow_pos hN0 _
  have e : (N : ℝ) * (N : ℝ) ^ 4 = (N : ℝ) ^ 5 := (pow_succ' _ 4).symm
  generalize (j : ℝ) ^ n = J at key hjn ⊢
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hjn hN4, one_mul, mul_assoc, e]
  exact key

set_option maxHeartbeats 2000000 in
/-- **`BoundaryCore` from the five pieces.** `L` must be large (`ev_trunc`). -/
theorem boundaryCore_of (L Δ : ℕ) (hL : 2000 < tau0 * (L + 1)) (hZ : ZCore Δ) (hP : PCore Δ)
    (hV : VCore L Δ) (hI : ICore L Δ) (hK : KCore Δ) : BoundaryCore L Δ := by
  obtain ⟨c1, c10, hZ⟩ := hZ
  obtain ⟨c2, c20, hP⟩ := hP
  obtain ⟨c3, c30, hV⟩ := hV
  obtain ⟨c4, c40, hI⟩ := hI
  obtain ⟨c5, c50, hK⟩ := hK
  obtain ⟨R, hR, Km, hKm, hmom⟩ := moment_bounds Δ
  refine ⟨min (min (min c1 c2) (min c3 c4)) (min c5 R),
    lt_min (lt_min (lt_min c10 c20) (lt_min c30 c40)) (lt_min c50 hR), fun c0 c00 hc => ?_⟩
  simp only [le_min_iff] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, hcR⟩ := hc
  obtain ⟨KZ, NZ, hZ⟩ := hZ c0 c00 h1
  obtain ⟨CP, CP0, NP, hP⟩ := hP c0 c00 h2
  obtain ⟨CV, CV0, NV, hV⟩ := hV c0 c00 h3
  obtain ⟨CI, CI0, NI, hI⟩ := hI c0 c00 h4 (CP + CV) (by linarith)
  obtain ⟨κ, κ0, NK, hK⟩ := hK c0 c00 h5
  obtain ⟨NT, hT⟩ := ev_trunc L Δ hL KZ (max (4 * Δ) (2 * CI / κ))
  set C : ℝ := CI + CP + CV + 2 with hC
  have hNκ : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ 4 * Real.exp (-(κ / 2 * N)) * Real.exp CI ≤ 1 := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (κ / 2) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := this.mul_const (Real.exp CI)
    rw [zero_mul] at h
    refine (h.eventually_le_const one_pos).mono fun N hN => le_trans (le_of_eq ?_) hN
    simp only [Function.comp]
    rw [show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul]
  obtain ⟨Nκ, hNκ⟩ := eventually_atTop.1 hNκ
  refine ⟨C, by positivity, max NZ (max NP (max NV (max NI (max NK (max NT Nκ))))),
    fun N hN j a hr G hG S hcl => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨hNZ, hNP, hNV, hNI, hNK, hNT, hNN⟩ := hN
  obtain ⟨M, Ms, M0, Mrow, Md, hP⟩ := hP N hNP j a hr G hG S hcl
  obtain ⟨N0', haj, hjB, hr2, htr⟩ := hT N hNT j a hr
  have N0 : (0 : ℝ) < N := by exact_mod_cast N0'
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  rw [max_le_iff] at hjB
  have ha1 : 1 ≤ a := hr.2.2.1
  have haΔ : a ≤ Δ := hr.2.2.2.1
  have hj4 : 4 * Δ ≤ j := by
    have : ((4 * Δ : ℕ) : ℝ) ≤ j := by push_cast; exact hjB.1
    exact_mod_cast this
  have hC0 : 0 ≤ C := by positivity
  refine ⟨M, Ms, M0, fun u => (Mrow u).trans (by linarith),
    fun v => (Md v).trans (div_le_div_of_nonneg_right (by linarith) hj0.le), fun l hl1 hl2 hl3 hl4 => ?_⟩
  have hAdm : Adm S a l := ⟨hl1, hl2, hl3, hl4⟩
  have hGr : IsRegular G j := (mem_filter.1 hG).2
  obtain ⟨hIlow, hIint⟩ := hI N hNI j a hr G hG
  have hIint := hIint S hcl.card
  set I : ℝ := I0 L G j a c0 with hIdef
  have I00 : 0 < I := (Real.exp_pos _).trans_le hIlow
  set Q : ℝ := (∑ u, ∑ v, dlt G S a j l u * M u v * dlt G S a j l v) / a with hQ
  have Q0 : 0 ≤ Q := by
    have d0' : ∀ v, 0 ≤ dlt G S a j l v := by
      intro v
      unfold dlt
      split_ifs <;> positivity
    refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_) (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (d0' u) (M0 u v)) (d0' v)
  set n : ℝ := (S.card : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set w : ℝ := Real.sqrt (N / (2 * π)) with hw
  have w0 : 0 ≤ w := Real.sqrt_nonneg _
  set N4 : ℝ := 1 / (N : ℝ) ^ 4 with hN4
  have N40 : 0 ≤ N4 := by positivity
  set E2 : ℝ := (CP + CV) * (n / j) + CP * Q + (CP + 1) * N4 with hE2
  -- pointwise bound
  set f : ℝ → ℝ := fun x => Real.exp (-(N * x ^ 2 / 2) + (Strunc L G j a x).re
    + (CP + CV) * (n * (x ^ 2 + |x|))) with hf
  have pt : ∀ x ∈ Set.Icc (-c0) c0,
      ‖(Real.exp (-(N * x ^ 2 / 2)) : ℂ) * WS G S j a (dB G S j a l) 1 x‖ ≤ f x * Real.exp E2 := by
    intro x hx
    have hx' : |x| ≤ c0 := abs_le.2 hx
    obtain ⟨F, hdc, hF0, hF⟩ := hZ N hNZ j a hr G hG S hcl x hx'
    have hxR : ‖(x : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hx'.trans hcR
    have hψ := (hmom j a ha1 haΔ hj4 x hxR).2.1
    have htrunc := truncationW L (WhatS G S j a x) hr2 hdc hF0 hF
    have h1mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) ((j : ℝ) ^ tau0) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_one]; linarith
    have hF1 := (hF 1 h1mem).1
    set Sig : ℂ := ∑ k ∈ range L, iteratedDeriv (k + 1) (fun t => log (WhatS G S j a x t)) 0
      / ((k + 1).factorial : ℂ) with hSig
    have hre : (F 1).re ≤ Sig.re + N4 := by
      have h := (Complex.re_le_norm _).trans (htrunc.trans htr)
      rw [sub_re] at h
      rw [hN4, one_div]; linarith
    have hW : WS G S j a (d0 S j a) 1 x = exp (F 1) * psi j a x ^ Sᶜ.card := by
      rw [hF1]
      unfold WhatS
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hψ)]
    have hWn : ‖WS G S j a (d0 S j a) 1 x‖ ≤ Real.exp ((StruncS L G S j a x).re + N4) := by
      rw [hW, norm_mul, norm_pow, Complex.norm_exp]
      have hψn : 0 < ‖psi j a x‖ := norm_pos_iff.2 hψ
      have e : ‖psi j a (x : ℂ)‖ ^ Sᶜ.card = Real.exp (Sᶜ.card * Real.log ‖psi j a x‖) := by
        rw [Real.exp_nat_mul, Real.exp_log hψn]
      have e2 : (StruncS L G S j a x).re = Sᶜ.card * Real.log ‖psi j a x‖ + Sig.re := by
        unfold StruncS
        rw [add_re, ← hSig, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.log_re]
      rw [e, ← Real.exp_add, Real.exp_le_exp, e2]
      linarith
    have hVx := hV N hNV j a hr G hG S hcl x hx'
    have hPx := hP l hAdm x hx'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (hPx.trans (mul_le_mul_of_nonneg_right hWn
      (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
    simp only [hf]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have a1 : CV * (n * (1 / (j : ℝ) + x ^ 2 + |x|))
        + CP * (n * (1 / (j : ℝ) + |x|) + Q + N4) + N4
        ≤ (CP + CV) * (n * (x ^ 2 + |x|)) + E2 := by
      have : 0 ≤ CP * (n * x ^ 2) := mul_nonneg CP0 (mul_nonneg n0 (sq_nonneg _))
      have e : (CP + CV) * (n * (x ^ 2 + |x|)) + E2
          - (CV * (n * (1 / (j : ℝ) + x ^ 2 + |x|)) + CP * (n * (1 / (j : ℝ) + |x|) + Q + N4) + N4)
          = CP * (n * x ^ 2) := by
        rw [hE2]; ring
      linarith
    linarith
  -- the central integral
  have fint : IntegrableOn f (Set.Icc (-c0) c0) := by
    by_contra h
    have hcont : ContinuousOn (fun x : ℝ => (Strunc L G j a x).re) (Set.Icc (-c0) c0) := by
      have ctx : Ctx Δ N j a G Km R := ⟨hGr, ha1, haΔ, hj4, hr.2.1, hKm, hR,
        fun y hy => hmom j a ha1 haΔ hj4 y hy⟩
      have hb : ∀ x ∈ Set.Icc (-c0) c0, ‖(x : ℂ)‖ ≤ R := by
        intro x hx
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 hx).trans hcR
      have hS : ContinuousOn (fun x : ℝ => (Sr L G j a 0 (x : ℂ)).re) (Set.Icc (-c0) c0) := by
        intro x hx
        exact (continuous_re.continuousAt.comp ((hasDerivAt_Sr ctx (hb x hx)
          (Nat.zero_le _)).continuousAt.comp continuous_ofReal.continuousAt)).continuousWithinAt
      exact hS.congr fun x hx => by simp only [Strunc_eq_Sr ctx (hb x hx)]
    exact h ((Real.continuous_exp.comp_continuousOn (((by fun_prop :
      Continuous fun x : ℝ => -((N : ℝ) * x ^ 2 / 2)).continuousOn.add hcont).add
        (by fun_prop : Continuous fun x : ℝ => (CP + CV) * (n * (x ^ 2 + |x|))).continuousOn)).integrableOn_Icc)
  have hJc : ‖JS G S j a l (Set.Icc (-c0) c0)‖
      ≤ I * Real.exp (CI * (n * (j : ℝ) ^ (-(10 * rho0)))) * Real.exp E2 := by
    unfold JS
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← hw]
    have hb : ‖∫ x in Set.Icc (-c0) c0, (Real.exp (-(N * x ^ 2 / 2)) : ℂ)
        * WS G S j a (dB G S j a l) 1 x‖ ≤ (∫ x in Set.Icc (-c0) c0, f x) * Real.exp E2 := by
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (fint.mul_const _) ?_
      exact (ae_restrict_mem measurableSet_Icc).mono pt
    refine (mul_le_mul_of_nonneg_left hb w0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hIint (Real.exp_pos _).le
  -- assembly
  have hKx := hK N hNK j a hr G hG S hcl l hAdm
  have hcore := core_eq G S N0' hGr (by omega) haj l
  set val : ℝ := core G S (a / j) (fun v => if v ∈ S then 0 else a - l v)
    / ∏ v ∈ Sᶜ, theta (a / j) (j - rdeg G S v) (a - l v) with hval
  have hv1 : val ≤ 2 * ‖JS G S j a l (Set.Icc (-c0) c0)‖ + Real.exp (-(κ * N)) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcore]
    have := norm_le_norm_add_norm_sub' (JS G S j a l Set.univ) (2 * JS G S j a l (Set.Icc (-c0) c0))
    rw [norm_mul, Complex.norm_ofNat] at this
    linarith
  set E1 : ℝ := CI * (n * (j : ℝ) ^ (-(10 * rho0))) + E2 with hE1
  have E10 : 0 ≤ E1 := by
    have : 0 ≤ n / j := div_nonneg n0 hj0.le
    have : 0 ≤ (j : ℝ) ^ (-(10 * rho0)) := Real.rpow_nonneg hj0.le _
    rw [hE1, hE2]
    have : 0 ≤ CP + CV := by linarith
    positivity
  have hsmall : Real.exp (-(κ * N)) ≤ I * N4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hIlow N40)
    have h6 : CI * (N / j) ≤ κ / 2 * N := by
      have h7 : 2 * CI / κ ≤ j := hjB.2
      rw [div_le_iff₀ κ0] at h7
      rw [mul_div_assoc', div_le_iff₀ hj0]
      have := mul_le_mul_of_nonneg_right h7 N0.le
      linarith
    have h8 := hNκ N hNN
    have h9 : Real.exp (-(κ / 2 * N)) * Real.exp CI ≤ N4 := by
      rw [hN4, le_div_iff₀ (pow_pos N0 4)]
      refine le_trans (le_of_eq (by ring)) h8
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have hfinal : val ≤ 2 * I * Real.exp (E1 + N4) := by
    have h1 : 2 * ‖JS G S j a l (Set.Icc (-c0) c0)‖ ≤ 2 * I * Real.exp E1 := by
      rw [hE1, Real.exp_add]
      linarith
    have h2 : Real.exp (-(κ * N)) ≤ 2 * I * Real.exp E1 * N4 := by
      refine hsmall.trans (mul_le_mul_of_nonneg_right ?_ N40)
      have := mul_le_mul_of_nonneg_left (Real.one_le_exp E10) (show 0 ≤ 2 * I by linarith)
      linarith
    refine hv1.trans ((add_le_add h1 h2).trans ?_)
    rw [Real.exp_add E1 N4, ← mul_assoc (2 * I)]
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp N4)
      (show 0 ≤ 2 * I * Real.exp E1 by positivity)
    linarith
  refine hfinal.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith))
  have hnj : n / j ≤ n * (j : ℝ) ^ (-(10 * rho0)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hj1 ?_) n0
    unfold rho0; norm_num
  set m : ℝ := n * (j : ℝ) ^ (-(10 * rho0)) with hm
  have m0 : 0 ≤ m := mul_nonneg n0 (Real.rpow_nonneg hj0.le _)
  have b1 := mul_le_mul_of_nonneg_left hnj (show 0 ≤ CP + CV by linarith)
  have eC : C * (m + Q + N4) = CI * m + (CP + CV) * m + CP * Q + (CP + 2) * N4
      + (2 * m + (CI + CV + 2) * Q + (CI + CV) * N4) := by
    rw [hC]; ring
  have : 0 ≤ 2 * m + (CI + CV + 2) * Q + (CI + CV) * N4 := by
    have : 0 ≤ CI + CV + 2 := by linarith
    have : 0 ≤ CI + CV := by linarith
    positivity
  rw [hE1, hE2]
  linarith

end

end BoundedDegree.Local.Core
