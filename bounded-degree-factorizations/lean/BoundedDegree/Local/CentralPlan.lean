module

public import BoundedDegree.Local.Coefficients.Exact
public import BoundedDegree.Local.PatternDefs
public import BoundedDegree.Local.Assembly

@[expose] public section

/-!
# `CentralStep` (no vertex removed) from three statements

`centralStep_of_steps` deduces `CentralStep` from:

* `ZStep` (§ 7) — no zero of `t ↦ Ŵ(t; Λ_x)` in `|t| ≤ j^τ`, with a logarithm of size `O(N)`;
* `CStep` (§ 8) — the central integral: `log(2 I₀ / c) = u(a)/N + O(Dev + j^(-3/2))`;
* `KStep` (§ 9) — the integral over `ℝ` is twice the central one, up to `e^(-κN)`.

The Gaussian identity XIV.4 and the truncation XVII.2 are proved here.
-/

namespace BoundedDegree.Local

open Finset Complex MeasureTheory Filter
open scoped Real Classical Topology

noncomputable section

def rho0 : ℝ := 1 / 1000
def tau0 : ℝ := 1 / 10 ^ 13

variable {N : ℕ}

/-- `ψ(x) = Λ[e^{xξ}]`. -/
def psi (j a : ℕ) (x : ℂ) : ℂ := ∫ φ, dens (a / j) j a φ * exp (x * xi (a / j) j (circ φ)) ∂arc

/-- The integrand of `𝒲(t, x)` on the torus. -/
def Wf (G : SimpleGraph (Fin N)) (j a : ℕ) (t x : ℂ) (φ : Fin N → ℝ) : ℂ :=
  (∏ v, dens (a / j) j a (φ v))
    * exp (x * (∑ v, xi (a / j) j (circ (φ v))) - t / (2 * N) * (∑ v, xi (a / j) j (circ (φ v))) ^ 2)
    * ∏ e ∈ G.edgeFinset, (1 + t * edgeW (fun v => xi (a / j) j (circ (φ v))) e / j)

/-- `𝒲(t, x)` (eq. (27) of the article, all `Λ_v = Λ`). -/
def Wc (G : SimpleGraph (Fin N)) (j a : ℕ) (t x : ℂ) : ℂ := ∫ φ, Wf G j a t x φ ∂(Measure.pi fun _ => arc)

/-- `Ŵ(t; Λ_x) = 𝒲(t, x) / ψ(x)^N`. -/
def What (G : SimpleGraph (Fin N)) (j a : ℕ) (x t : ℂ) : ℂ := Wc G j a t x / psi j a x ^ N

/-- The local polynomial `S(x)`: the truncation at order `L` in `t` of `log 𝒲(t, x)`, at `t = 1`. -/
def Strunc (L : ℕ) (G : SimpleGraph (Fin N)) (j a : ℕ) (x : ℂ) : ℂ :=
  N * log (psi j a x)
    + ∑ n ∈ range L, iteratedDeriv (n + 1) (fun t => log (What G j a x t)) 0 / ((n + 1).factorial : ℂ)

/-- `J(I) = √(N/2π) ∫_I e^{-N x²/2} 𝒲(1, x) dx`. -/
def Jint (G : SimpleGraph (Fin N)) (j a : ℕ) (I : Set ℝ) : ℂ :=
  (Real.sqrt (N / (2 * π)) : ℂ) * ∫ x in I, (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * Wc G j a 1 x

/-- The central integral `I₀`. -/
def I0 (L : ℕ) (G : SimpleGraph (Fin N)) (j a : ℕ) (c0 : ℝ) : ℝ :=
  Real.sqrt (N / (2 * π)) *
    ∫ x in Set.Icc (-c0) c0, Real.exp (-(N * x ^ 2 / 2) + (Strunc L G j a x).re)

/-- **(Z), § 7**: zero-free disc and holomorphic logarithm for every `a`. -/
def ZStep (Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ (K : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
    ∀ G ∈ regs N j, SmallNorm j rho0 G univ → ∀ x : ℝ, |x| ≤ c0 →
      0 < (psi j a x).re ∧ (psi j a x).im = 0 ∧
      ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (Metric.ball 0 ((j : ℝ) ^ tau0)) ∧ F 0 = 0 ∧
        (∀ t ∈ Metric.closedBall (0 : ℂ) ((j : ℝ) ^ tau0), exp (F t) = What G j a x t ∧ ‖F t‖ ≤ K * N) ∧
        (F 1).im = 0

/-- **(C), § 8**: the central integral, for every `j`-regular graph. -/
def CStep (L Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ K : ℝ,
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a → ∀ G ∈ regs N j,
      0 < I0 L G j a c0 ∧
      |Real.log (2 * I0 L G j a c0 / cc) - uu a / N| ≤ K * (devL L N j G + (j : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      |K * (devL L N j G + (j : ℝ) ^ (-(3 / 2 : ℝ)))| ≤ ε * N

/-- **(K), § 9**: the two zones `x ≈ 0` and `x ≈ -2√a` carry the integral. -/
def KStep (Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ κ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
    ∀ G ∈ regs N j, SmallNorm j rho0 G univ →
      ‖Jint G j a Set.univ - 2 * Jint G j a (Set.Icc (-c0) c0)‖ ≤ Real.exp (-(κ * N))

/-! ## XIV.4: the Gaussian identity -/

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

lemma continuous_xi {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) :
    Continuous fun φ => xi (a / j) j (circ φ) := by
  have h1 : Continuous fun φ => (Real.sqrt (j * (a / j) * (1 - a / j)) : ℂ) * (circ φ - 1) :=
    continuous_const.mul (continuous_circ.sub continuous_const)
  have h2 : Continuous fun φ => denom (a / j) (circ φ) := by
    unfold denom; exact continuous_const.add (continuous_const.mul continuous_circ)
  exact h1.div h2 (fun φ => denom_ne_zero (p := (a : ℝ) / j) (by positivity) hp2 φ)

lemma continuous_dens {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) : Continuous (dens (a / j) j a) := by
  unfold dens
  refine Continuous.div_const (Continuous.mul ?_ ((continuous_circ.inv₀ circ_ne_zero).pow _)) _
  exact (by unfold denom; exact continuous_const.add (continuous_const.mul continuous_circ) :
    Continuous fun φ => denom (a / j) (circ φ)).pow _

/-- The integrability and the value of the `x`-integral. -/
lemma Jint_univ (G : SimpleGraph (Fin N)) {j a : ℕ} (hN : 0 < N) (hp2 : (a : ℝ) / j < 1 / 2) :
    Integrable (fun x : ℝ => (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * Wc G j a 1 x) ∧
      Jint G j a Set.univ = localMoment G j a := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set X : ℝ → ℂ := fun φ => xi (a / j) j (circ φ) with hX
  set s : (Fin N → ℝ) → ℂ := fun φ => ∑ v, X (φ v) with hs
  set R : (Fin N → ℝ) → ℂ := fun φ => (∏ v, dens (a / j) j a (φ v))
    * exp (-(1 / (2 * N)) * s φ ^ 2) * ∏ e ∈ G.edgeFinset, (1 + edgeW (fun v => X (φ v)) e / j) with hR
  set F : ℝ → (Fin N → ℝ) → ℂ := fun x φ =>
    (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * exp (x * s φ) * R φ with hF
  have hFW : ∀ (x : ℝ), (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * Wc G j a 1 x
      = ∫ φ, F x φ ∂(Measure.pi fun _ => arc) := by
    intro x
    rw [Wc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have e2 : exp ((x : ℂ) * s φ - 1 / (2 * N) * s φ ^ 2)
        = exp (x * s φ) * exp (-(1 / (2 * N)) * s φ ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [hF, hR, Wf, one_mul]
    simp only [hs, hX] at e2 ⊢
    rw [e2]; ring
  have cX : Continuous X := continuous_xi hp2
  have cs : Continuous s := continuous_finsetSum _ fun v _ => cX.comp (continuous_apply v)
  have cR : Continuous R := by
    refine (Continuous.mul (continuous_finsetProd _ fun v _ =>
      (continuous_dens hp2).comp (continuous_apply v)) (Complex.continuous_exp.comp
        (continuous_const.mul (cs.pow 2)))).mul (continuous_finsetProd _ fun e _ => ?_)
    refine continuous_const.add (Continuous.div_const ?_ _)
    unfold edgeW
    refine continuous_finsetProd _ fun v _ => ?_
    split_ifs
    · exact cX.comp (continuous_apply v)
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
  · rw [Jint, setIntegral_univ]
    simp only [hFW]
    rw [integral_integral_swap hint, ← integral_const_mul, localMoment]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have h : ∫ x : ℝ, F x φ = (∫ x : ℝ, (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * exp (x * s φ)) * R φ := by
      simp only [hF]
      exact integral_mul_const _ _
    simp only
    rw [h, ← mul_assoc, gauss_line hN]
    have e : exp (s φ ^ 2 / (2 * N)) * exp (-(1 / (2 * N)) * s φ ^ 2) = 1 := by
      rw [← Complex.exp_add,
        show s φ ^ 2 / (2 * N) + -(1 / (2 * N)) * s φ ^ 2 = 0 by ring, Complex.exp_zero]
    simp only [hR, hX]
    linear_combination ((∏ v, dens (a / j) j a (φ v))
      * ∏ e ∈ G.edgeFinset, (1 + edgeW (fun v => xi (a / j) j (circ (φ v))) e / j)) * e

/-! ## XVII.2: truncation -/

lemma truncation (L : ℕ) (G : SimpleGraph (Fin N)) (j a : ℕ) (x : ℂ) {F : ℂ → ℂ} {r C : ℝ}
    (hr : 2 ≤ r) (hdc : DiffContOnCl ℂ F (Metric.ball 0 r)) (h0 : F 0 = 0)
    (hF : ∀ t ∈ Metric.closedBall (0 : ℂ) r, exp (F t) = What G j a x t ∧ ‖F t‖ ≤ C) :
    ‖F 1 - ∑ n ∈ range L,
        iteratedDeriv (n + 1) (fun t => log (What G j a x t)) 0 / ((n + 1).factorial : ℂ)‖
      ≤ 2 * C * (r⁻¹) ^ (L + 1) := by
  have hr0 : 0 < r := by linarith
  have hC : 0 ≤ C := (norm_nonneg _).trans (hF 0 (Metric.mem_closedBall_self hr0.le)).2
  have hcont : ContinuousAt F 0 :=
    hdc.differentiableOn.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr0)
  have heq : (fun t => log (What G j a x t)) =ᶠ[𝓝 0] F := by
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
  have hco : ∀ n : ℕ, iteratedDeriv n (fun t => log (What G j a x t)) 0 = iteratedDeriv n F 0 :=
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

/-! ## The assembly -/

private lemma ev_central (L : ℕ) (hL : 2000 < tau0 * (L + 1)) (K U κ : ℝ) (hκ : 0 < κ) (Δ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
      0 < N ∧ (a : ℝ) / j < 1 / 2 ∧ 2 * a < j ∧ 2 ≤ (j : ℝ) ^ tau0 ∧
      2 * (K * N) * (((j : ℝ) ^ tau0)⁻¹) ^ (L + 1) ≤ ((N : ℝ) ^ 5)⁻¹ ∧
      Real.exp (-(κ * N / 2)) * Real.exp U ≤ ((N : ℝ) ^ 5)⁻¹ ∧ 10 ≤ (N : ℝ) := by
  have ht : (0 : ℝ) < tau0 := by unfold tau0; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ≥ M, 2 ≤ x ^ tau0 :=
    eventually_atTop.1 ((tendsto_rpow_atTop ht).eventually_ge_atTop 2)
  obtain ⟨N1, h1⟩ := bN_large (max M (max (2 ^ 200) (max (2 * |K|) (2 * (Δ : ℝ) + 1))))
  have h5 : Tendsto (fun N : ℕ => (N : ℝ) ^ (5 : ℕ) * Real.exp (-(κ / 2 * N)) * Real.exp U)
      atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (κ / 2) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := this.mul_const (Real.exp U)
    rw [zero_mul] at h
    refine h.congr fun N => ?_
    simp only [Function.comp]
    rw [show ((5 : ℝ)) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul]
  obtain ⟨N2, h2⟩ := eventually_atTop.1 (h5.eventually_le_const one_pos)
  refine ⟨max N1 (max N2 10), fun N hN j a hR => ?_⟩
  obtain ⟨hbj, hjN, ha1, haΔ, -, -⟩ := hR
  have hN10 : 10 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hj := h1 N (le_trans (le_max_left _ _) hN) j hbj
  simp only [max_le_iff] at hj
  obtain ⟨hjM, hj200, hjK, hjΔ⟩ := hj
  have haj : 2 * a < j := by
    have : (2 : ℝ) * a < j := by
      have : (a : ℝ) ≤ Δ := by exact_mod_cast haΔ
      linarith
    exact_mod_cast this
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hp2 : (a : ℝ) / j < 1 / 2 := by
    rw [div_lt_iff₀ hj0]
    have : (2 : ℝ) * a < j := by exact_mod_cast haj
    linarith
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
  refine ⟨by omega, hp2, haj, hM _ hjM, ?_, ?_, by exact_mod_cast hN10⟩
  · obtain ⟨n, hn, hn1, hnr⟩ : ∃ n : ℕ, (n : ℝ) = 2000 ∧ 1207 ≤ n ∧ 0 < n :=
      ⟨2000, by norm_num, by norm_num, by norm_num⟩
    have hpow : (((j : ℝ) ^ tau0)⁻¹) ^ (L + 1) ≤ ((j : ℝ) ^ n)⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast ((j : ℝ) ^ tau0), ← Real.rpow_mul hj0.le]
      refine inv_anti₀ (by positivity) ?_
      rw [← Real.rpow_natCast (j : ℝ) n]
      refine Real.rpow_le_rpow_of_exponent_le hj1 ?_
      rw [hn]; push_cast; linarith
    have key : 2 * |K| * (N : ℝ) ^ 6 ≤ (j : ℝ) ^ n := by
      calc 2 * |K| * (N : ℝ) ^ 6 ≤ (j : ℝ) * ((j : ℝ) ^ 201) ^ 6 :=
            mul_le_mul hjK (pow_le_pow_left₀ hN0.le hNj 6) (by positivity) hj0.le
        _ = (j : ℝ) ^ 1207 := by rw [← pow_mul, ← pow_succ']
        _ ≤ (j : ℝ) ^ n := pow_le_pow_right₀ hj1 hn1
    have hK : 2 * (K * N) ≤ 2 * |K| * N := by
      have := mul_le_mul_of_nonneg_right (le_abs_self K) hN0.le
      linarith
    refine (mul_le_mul hK hpow (by positivity) (by positivity)).trans ?_
    have hj2000 : (0 : ℝ) < (j : ℝ) ^ n := pow_pos hj0 n
    have hN5 : (0 : ℝ) < (N : ℝ) ^ 5 := pow_pos hN0 _
    have e : (N : ℝ) * (N : ℝ) ^ 5 = (N : ℝ) ^ 6 := (pow_succ' _ 5).symm
    generalize (j : ℝ) ^ n = J at key hj2000 ⊢
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hj2000 hN5, one_mul, mul_assoc, e]
    exact key
  · have := h2 N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hN5 : (0 : ℝ) < (N : ℝ) ^ 5 := pow_pos hN0 _
    rw [show κ * N / 2 = κ / 2 * N by ring, inv_eq_one_div, le_div_iff₀ hN5]
    refine le_trans (le_of_eq (by ring)) this

/-- **`CentralStep` follows from (Z), (C), (K)** and the cleaning. -/
theorem centralStep_of_steps (D : Data) (L Δ : ℕ) (hL : 2000 < tau0 * (L + 1))
    (hDev : ∀ N j a (G : SimpleGraph (Fin N)), D.Dev N j a G = devL L N j G)
    (hclean : CleaningStep D rho0) (hZ : ZStep Δ) (hC : CStep L Δ) (hK : KStep Δ) :
    ∃ CY > (0 : ℝ), CentralStep D Δ CY := by
  obtain ⟨c1, hc1, hZ⟩ := hZ
  obtain ⟨c2, hc2, hC⟩ := hC
  obtain ⟨c3, hc3, hK⟩ := hK
  obtain ⟨c0, hc0, h1, h2, h3⟩ : ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ c1 ∧ c0 ≤ c2 ∧ c0 ≤ c3 :=
    ⟨min c1 (min c2 c3), lt_min hc1 (lt_min hc2 hc3), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨KZ, NZ, hZ⟩ := hZ c0 hc0 h1
  obtain ⟨KC, hC⟩ := hC c0 hc0 h2
  obtain ⟨κ, hκ, NK, hK⟩ := hK c0 hc0 h3
  obtain ⟨NC, hC⟩ := hC (κ / 2) (by positivity)
  obtain ⟨NE, hE⟩ := ev_central L hL KZ (1 / 4 + 1 / 12 - Real.log cc) κ hκ Δ
  obtain ⟨NL, hclean⟩ := hclean
  refine ⟨|KC| + 1, by positivity, max NZ (max NK (max NC (max NE NL))), ?_⟩
  intro N hN j a hR G hG hfail hrem
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨hNZ, hNK, hNC, hNE, hNL⟩ := hN
  obtain ⟨hN0, hp2, haj, hr2, htr, hexp, hN10⟩ := hE N hNE j a hR
  have hR' := hR
  obtain ⟨hbj, hjN, ha1, haΔ, hNj, hNa⟩ := hR'
  have hN0' : (0 : ℝ) < N := by linarith
  -- the kept set is everything
  have hclean' := ((hclean N hNL j hbj hjN hNj).2.1 G hG hfail).1
  have hS : D.S N j G = ∅ := not_nonempty_iff_eq_empty.1 hrem
  have hnorm : SmallNorm j rho0 G univ := by
    have := hclean'.norm
    rwa [hS, compl_empty] at this
  have hGr : IsRegular G j := (mem_filter.1 hG).2
  obtain ⟨hI, hlog, hsmall⟩ := hC N hNC j a hR G hG
  set S : ℝ → ℂ := fun x => Strunc L G j a x with hSdef
  have hI0 : I0 L G j a c0 = Real.sqrt (N / (2 * π)) *
      ∫ x in Set.Icc (-c0) c0, Real.exp (-(N * x ^ 2 / 2) + (S x).re) := rfl
  have hint : IntegrableOn (fun x => Real.exp (-(N * x ^ 2 / 2) + (S x).re)) (Set.Icc (-c0) c0) := by
    by_contra h
    rw [hI0, integral_undef h, mul_zero] at hI
    exact lt_irrefl _ hI
  set ε : ℝ := ((N : ℝ) ^ 5)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 10000 := by
    have : (10 : ℝ) ^ 5 ≤ (N : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hN10 5
    rw [hε, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) this)
  -- pointwise comparison of W(1, x) with exp S(x)
  have hW : ∀ x ∈ Set.Icc (-c0) c0,
      ‖Wc G j a 1 x - (Real.exp ((S x).re) : ℂ)‖ ≤ Real.exp ((S x).re) * (4 * ε) := by
    intro x hx
    have hx' : |x| ≤ c0 := abs_le.2 hx
    obtain ⟨hre, him, F, hd, h0, hF, hF1⟩ := hZ N hNZ j a hR G hG hnorm x hx'
    have htr' := truncation L G j a x hr2 hd h0 hF
    set Sig : ℂ := ∑ n ∈ range L,
      iteratedDeriv (n + 1) (fun t => log (What G j a x t)) 0 / ((n + 1).factorial : ℂ) with hSig
    set E : ℂ := F 1 - Sig with hEdef
    have hE : ‖E‖ ≤ ε := htr'.trans htr
    have hψ : psi j a x = ((psi j a x).re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hψ0 : psi j a x ≠ 0 := fun h => by rw [h] at hre; simp at hre
    have hlogim : (log (psi j a x)).im = 0 := by
      rw [hψ, ← Complex.ofReal_log hre.le]; exact Complex.ofReal_im _
    have h1mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) ((j : ℝ) ^ tau0) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_one]; linarith
    have hWc : Wc G j a 1 x = exp (S x + E) := by
      have h1 := (hF 1 h1mem).1
      have hS' : S x = N * log (psi j a x) + Sig := rfl
      have : S x + E = N * log (psi j a x) + F 1 := by rw [hS', hEdef]; ring
      rw [this, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hψ0, h1, What,
        mul_div_cancel₀ _ (pow_ne_zero _ hψ0)]
    have hSim : (S x).im = -E.im := by
      have hS' : S x = N * log (psi j a x) + Sig := rfl
      have e1 : (N * log (psi j a x)).im = 0 := by
        rw [Complex.mul_im, hlogim]; simp
      have e2 : Sig = F 1 - E := by rw [hEdef]; ring
      rw [hS', Complex.add_im, e1, e2, Complex.sub_im, hF1]; ring
    set w : ℂ := ((S x).im : ℂ) * I + E with hw
    have hwn : ‖w‖ ≤ 2 * ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hSim, abs_neg]
      linarith [Complex.abs_im_le_norm E]
    have hsplit : S x + E = ((S x).re : ℂ) + w := by
      rw [hw, ← add_assoc, Complex.re_add_im]
    rw [hWc, hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← mul_sub_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)
  -- the central integrals
  obtain ⟨hJi, hJu⟩ := Jint_univ G (j := j) (a := a) hN0 hp2
  have hcentral : ‖Jint G j a (Set.Icc (-c0) c0) - (I0 L G j a c0 : ℂ)‖ ≤ 4 * ε * I0 L G j a c0 := by
    have e : (I0 L G j a c0 : ℂ) = (Real.sqrt (N / (2 * π)) : ℂ) *
        ∫ x in Set.Icc (-c0) c0, ((Real.exp (-(N * x ^ 2 / 2) + (S x).re) : ℝ) : ℂ) := by
      rw [hI0, Complex.ofReal_mul]
      exact congrArg _ integral_ofReal.symm
    have hi2 : IntegrableOn (fun x => ((Real.exp (-(N * x ^ 2 / 2) + (S x).re) : ℝ) : ℂ))
        (Set.Icc (-c0) c0) := hint.ofReal
    have hi1 : IntegrableOn (fun x : ℝ => (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * Wc G j a 1 x)
        (Set.Icc (-c0) c0) := hJi.integrableOn
    rw [e, Jint, ← mul_sub, ← integral_sub hi1 hi2, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hI0]
    have hb : ‖∫ x in Set.Icc (-c0) c0, ((Real.exp (-(N * x ^ 2 / 2)) : ℂ) * Wc G j a 1 x
          - ((Real.exp (-(N * x ^ 2 / 2) + (S x).re) : ℝ) : ℂ))‖
        ≤ ∫ x in Set.Icc (-c0) c0, Real.exp (-(N * x ^ 2 / 2) + (S x).re) * (4 * ε) := by
      refine norm_integral_le_of_norm_le (hint.mul_const _) ?_
      refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
      rw [Real.exp_add, Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hW x hx) (Real.exp_pos _).le
    rw [integral_mul_const] at hb
    refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans (le_of_eq (by ring))
  have hKK := hK N hNK j a hR G hG hnorm
  set I := I0 L G j a c0 with hIdef
  set r : ℝ := (Zf G a : ℝ) / Bf N j a with hr
  have hlm : localMoment G j a = ((cc * r : ℝ) : ℂ) := by
    rw [localMoment_eq_Bf G hGr ha1 haj hNa hNj, hr, mul_div_assoc]
  have hmain : |cc * r - 2 * I| ≤ Real.exp (-(κ * N)) + 8 * ε * I := by
    have h4 : ‖((cc * r - 2 * I : ℝ) : ℂ)‖ ≤ Real.exp (-(κ * N)) + 8 * ε * I := by
      have e : ((cc * r - 2 * I : ℝ) : ℂ)
          = (Jint G j a Set.univ - 2 * Jint G j a (Set.Icc (-c0) c0))
            + 2 * (Jint G j a (Set.Icc (-c0) c0) - (I : ℂ)) := by
        rw [hJu, hlm]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_two]
      linarith
    rwa [Complex.norm_real, Real.norm_eq_abs] at h4
  -- logarithms
  have hcc : 0 < cc := cc_pos
  have h2I : 0 < 2 * I / cc := div_pos (by linarith) hcc
  have hex : Real.exp (-(κ * N)) ≤ ε * (2 * I) := by
    have h4 : -(|uu a / N| + κ / 2 * N) ≤ Real.log (2 * I / cc) := by
      have h5 := abs_le.1 (hlog.trans (le_abs_self _))
      have h6 := neg_abs_le (uu a / N)
      linarith [h5.1]
    have hu : |uu a / N| ≤ 1 / 4 + 1 / 12 := by
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      have h7 : |uu a| ≤ 1 / 4 + 1 / 12 := by
        unfold uu
        have h8 : (1 : ℝ) / (12 * a) ≤ 1 / 12 := by
          apply one_div_le_one_div_of_le (by norm_num); linarith
        have h9 : (0 : ℝ) ≤ 1 / (12 * a) := by positivity
        rw [abs_le]; constructor <;> linarith
      rw [abs_div, Nat.abs_cast]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans h7
    have h8 : cc * Real.exp (-(1 / 4 + 1 / 12 + κ / 2 * N)) ≤ 2 * I := by
      have := (Real.le_log_iff_exp_le h2I).1 (le_trans (by linarith) h4 :
        -(1 / 4 + 1 / 12 + κ / 2 * N) ≤ Real.log (2 * I / cc))
      rw [le_div_iff₀ hcc] at this
      linarith
    have h9 : Real.exp (-(κ * N))
        = (Real.exp (-(κ * N / 2)) * Real.exp (1 / 4 + 1 / 12 - Real.log cc))
          * (cc * Real.exp (-(1 / 4 + 1 / 12 + κ / 2 * N))) := by
      conv_rhs => rw [show cc = Real.exp (Real.log cc) from (Real.exp_log hcc).symm]
      rw [Real.log_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [h9]
    exact mul_le_mul hexp h8 (mul_nonneg hcc.le (Real.exp_pos _).le) hε0.le
  have hrel : |cc * r / (2 * I) - 1| ≤ 5 * ε := by
    have h2 : (0 : ℝ) < 2 * I := by linarith
    rw [div_sub_one h2.ne', abs_div, abs_of_pos h2, div_le_iff₀ h2]
    linarith
  have hrel' := abs_le.1 hrel
  have hq : 0 < cc * r / (2 * I) := by linarith [hrel'.1]
  have hr0 : 0 < r := by
    have : 0 < cc * r := by
      have := mul_pos hq (by linarith : (0 : ℝ) < 2 * I)
      rwa [div_mul_cancel₀] at this
      linarith
    exact pos_of_mul_pos_right this hcc.le
  have hlq : |Real.log (cc * r / (2 * I))| ≤ 10 * ε := by
    have h1 := Real.log_le_sub_one_of_pos hq
    have h2 := Real.one_sub_inv_le_log_of_pos hq
    have h3 : 1 - 10 * ε ≤ 1 - (cc * r / (2 * I))⁻¹ + 1 - 1 + 0 ∨ True := Or.inr trivial
    have h4 : (cc * r / (2 * I))⁻¹ ≤ 1 + 10 * ε := by
      rw [inv_le_iff_one_le_mul₀ hq]
      have h5 : (1 + 10 * ε) * (1 - 5 * ε) ≤ (1 + 10 * ε) * (cc * r / (2 * I)) :=
        mul_le_mul_of_nonneg_left (by linarith [hrel'.1]) (by linarith)
      have h6 : ε * ε ≤ ε * (1 / 10000) := mul_le_mul_of_nonneg_left hε1 hε0.le
      nlinarith
    rw [abs_le]
    constructor <;> linarith [hrel'.2]
  have hXv : Xv j a G = r / Real.exp (uu a / N) := by rw [Xv, hr, div_div]
  have hX0 : 0 < Xv j a G := by rw [hXv]; exact div_pos hr0 (Real.exp_pos _)
  refine ⟨hX0, ?_⟩
  have hlX : Real.log (Xv j a G)
      = Real.log (cc * r / (2 * I)) + (Real.log (2 * I / cc) - uu a / N) := by
    have h2 : (2 * I) ≠ 0 := by linarith
    rw [hXv, Real.log_div hr0.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (mul_pos hcc hr0).ne' h2, Real.log_div h2 hcc.ne', Real.log_mul hcc.ne' hr0.ne']
    ring
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hjNr : (j : ℝ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
  have hε32 : 10 * ε ≤ (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h1 : 10 * ε ≤ ((N : ℝ) ^ 2)⁻¹ := by
      have h3 : 10 ≤ (N : ℝ) ^ 3 := by
        have : (N : ℝ) ≤ (N : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        linarith
      have h2 : (N : ℝ) ^ 5 = (N : ℝ) ^ 2 * (N : ℝ) ^ 3 := by rw [← pow_add]
      rw [hε, h2, mul_inv, mul_left_comm]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact h3
    refine h1.trans ?_
    rw [Real.rpow_neg (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    calc (j : ℝ) ^ (3 / 2 : ℝ) ≤ (j : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num)
      _ = (j : ℝ) ^ 2 := Real.rpow_two _
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hjNr 2
  have hdev := devL_nonneg L N j G
  have hj32 : (0 : ℝ) ≤ (j : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  rw [hlX]
  unfold Yv
  rw [hDev]
  refine (abs_add_le _ _).trans ?_
  have h1 := hlog.trans (mul_le_mul_of_nonneg_right (le_abs_self KC) (add_nonneg hdev hj32))
  have e : (|KC| + 1) * (devL L N j G + (j : ℝ) ^ (-(3 / 2 : ℝ)))
      = |KC| * (devL L N j G + (j : ℝ) ^ (-(3 / 2 : ℝ)))
        + (devL L N j G + (j : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
  rw [e]
  linarith

end

end BoundedDegree.Local
