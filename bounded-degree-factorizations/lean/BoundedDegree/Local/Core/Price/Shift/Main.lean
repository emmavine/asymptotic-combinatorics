module

public import BoundedDegree.Local.Core.Price.Shift.Gu

@[expose] public section

/-!
# `ShiftCore` from `CoefCore`
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open BoundedDegree.Local.Core.Poly
open BoundedDegree.Local.Core.Price
open BoundedDegree.Local.Boundary (GC)
open Finset Complex MeasureTheory Filter Matrix
open scoped Real Topology Classical

noncomputable section

variable {N : ℕ}

/-! ## Taylor truncation, Schur -/

lemma taylor0 (L : ℕ) {F : ℂ → ℂ} {r C : ℝ} (hr : 2 ≤ r) (hdc : DiffContOnCl ℂ F (Metric.ball 0 r))
    (h0 : F 0 = 0) (hF : ∀ t ∈ Metric.sphere (0 : ℂ) r, ‖F t‖ ≤ C) (C0 : 0 ≤ C) :
    ‖F 1‖ ≤ (∑ n ∈ range L, ‖iteratedDeriv (n + 1) F 0‖ / ((n + 1).factorial : ℝ))
      + 2 * C * (r⁻¹) ^ (L + 1) := by
  have hr0 : 0 < r := by linarith
  set T : ℕ → ℂ := fun n => iteratedDeriv n F 0 / (n.factorial : ℂ) with hT
  have hsum : HasSum T (F 1) := by
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith
    have := Complex.hasSum_taylorSeries_on_ball hdc.differentiableOn h1
    refine this.congr_fun fun n => ?_
    simp [hT, div_eq_inv_mul]
  have hbound : ∀ n, ‖T n‖ ≤ C * (r⁻¹) ^ n := by
    intro n
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr0 hdc hF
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
  have tail := tsum_of_norm_bounded hg (f := fun n => T (n + (L + 1))) fun n => by
    refine (hbound _).trans (le_of_eq ?_)
    rw [pow_add]; ring
  rw [htail.tsum_eq] at tail
  have two : (1 - r⁻¹)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have t2 : ‖F 1 - ∑ n ∈ range L, T (n + 1)‖ ≤ 2 * C * (r⁻¹) ^ (L + 1) := by
    refine tail.trans ?_
    have := mul_le_mul_of_nonneg_left two (mul_nonneg C0 (pow_nonneg hq0 (L + 1)))
    linarith
  have s : ‖∑ n ∈ range L, T (n + 1)‖
      ≤ ∑ n ∈ range L, ‖iteratedDeriv (n + 1) F 0‖ / ((n + 1).factorial : ℝ) := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => ?_))
    simp only [hT]
    rw [norm_div, Complex.norm_natCast]
  have := norm_le_norm_add_norm_sub' (F 1) (∑ n ∈ range L, T (n + 1))
  linarith

lemma schur {M : Matrix (Fin N) (Fin N) ℂ} {q : ℝ} (q0 : 0 ≤ q) (row : ∀ w, ∑ u, ‖M w u‖ ≤ q)
    (col : ∀ u, ∑ w, ‖M w u‖ ≤ q) (h : Fin N → ℂ) :
    ∑ w, ‖(M *ᵥ h) w‖ ^ 2 ≤ q ^ 2 * ∑ u, ‖h u‖ ^ 2 := by
  have one : ∀ w, ‖(M *ᵥ h) w‖ ^ 2 ≤ q * ∑ u, ‖M w u‖ * ‖h u‖ ^ 2 := by
    intro w
    have h1 : ‖(M *ᵥ h) w‖ ≤ ∑ u, ‖M w u‖ * ‖h u‖ := by
      change ‖∑ u, M w u * h u‖ ≤ _
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun u _ => ?_))
      exact norm_mul _ _
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun u => Real.sqrt ‖M w u‖)
      (fun u => Real.sqrt ‖M w u‖ * ‖h u‖)
    have e1 : ∀ u, Real.sqrt ‖M w u‖ * (Real.sqrt ‖M w u‖ * ‖h u‖) = ‖M w u‖ * ‖h u‖ := fun u => by
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have e2 : ∀ u, Real.sqrt ‖M w u‖ ^ 2 = ‖M w u‖ := fun u => Real.sq_sqrt (norm_nonneg _)
    have e3 : ∀ u, (Real.sqrt ‖M w u‖ * ‖h u‖) ^ 2 = ‖M w u‖ * ‖h u‖ ^ 2 := fun u => by
      rw [mul_pow, e2]
    simp only [e1, e2, e3] at cs
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (cs.trans (mul_le_mul_of_nonneg_right (row w)
      (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))))
  refine (sum_le_sum fun w _ => one w).trans ?_
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ q0
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col u) (sq_nonneg _)

/-! ## `Hc` as a function of `t`, and its derivative in `h` -/

lemma Hc_zero (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (x : ℝ) (d : Fin N → ℝ → ℂ)
    (t : ℂ) : Hc G S j a x d t 0 = ∫ φ, Wt G S j a x d t φ ∂(Measure.pi fun _ => arc) := by
  rw [Hc_eq]
  exact integral_congr_ae (Eventually.of_forall fun φ => by simp)

section
variable {Δ j a K : ℕ} {T u : ℝ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {x : ℝ}
  {d : Fin N → ℝ → ℂ} (h : Set0 Δ N j a K T u G S x d)
include h

lemma cont_Wt (t : ℂ) : Continuous (Wt G S j a x d t) := by
  have ce : ∀ v : Fin N, Continuous fun φ : Fin N → ℝ => et S j a x d v (φ v) :=
    fun v => (cont_et h.b h.x1 h.hx h.hd v).comp (continuous_apply v)
  have cs : ∀ v : Fin N, Continuous fun φ : Fin N → ℝ => site S j a x d v (φ v) :=
    fun v => (cont_site h.b h.x1 h.hx h.hd v).comp (continuous_apply v)
  unfold Wt
  refine ((continuous_finsetProd _ fun v _ => cs v).mul (Complex.continuous_exp.comp
    (continuous_const.mul (continuous_finsetSum _ fun a' _ => continuous_finsetSum _ fun b' _ =>
      (continuous_const.mul (ce a')).mul (ce b'))))).mul
    (continuous_finsetProd _ fun e _ => continuous_const.add (meas_Rf (GC G S) j a h.loc t e))

lemma Wt_bound : ∃ C, ∀ t : ℂ, ‖t‖ ≤ T → ∀ φ, ‖Wt G S j a x d t φ‖ ≤ C := by
  have T0 : 0 ≤ T := zero_le_one.trans h.T1
  refine ⟨cD Δ ^ N * Real.exp (T / 2 * ∑ a' : Fin N, ∑ b' : Fin N, ‖(BC G S j a' b' : ℂ)‖ * cR Δ ^ 2)
    * (1 + 3 * (T * R0 Δ ^ 2 / j) ^ 2) ^ (GC G S).edgeFinset.card, fun t ht φ => ?_⟩
  have cD00 := cD0 Δ
  have cR00 := cR0 Δ
  unfold Wt
  rw [norm_mul, norm_mul]
  refine mul_le_mul (mul_le_mul ?_ ?_ (norm_nonneg _) (pow_nonneg cD00 _)) ?_ (norm_nonneg _)
    (mul_nonneg (pow_nonneg cD00 _) (Real.exp_pos _).le)
  · rw [norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ =>
      site_le h.b h.x1 h.hx h.hd v (φ v)).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]
  · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, norm_div, Complex.norm_two]
    refine mul_le_mul (div_le_div_of_nonneg_right ht zero_le_two) ?_ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans (sum_le_sum fun a' _ => (norm_sum_le _ _).trans
      (sum_le_sum fun b' _ => ?_))
    rw [norm_mul, norm_mul, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (et_le h.b h.x1 h.hx h.hd a' _)
      (et_le h.b h.x1 h.hx h.hd b' _) (norm_nonneg _) cR00) (norm_nonneg _)
  · rw [norm_prod, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => (norm_add_le _ _).trans ?_
    rw [norm_one]
    have := Rf_le (GC G S) j a h.loc ht h.TR e φ
    linarith

omit h in
lemma diff_Wt (t φ) : DifferentiableAt ℂ (fun s => Wt G S j a x d s φ) t := by
  unfold Wt
  refine ((differentiableAt_const _).mul (((differentiableAt_id.div_const 2).mul_const _).cexp)).mul
    (DifferentiableAt.fun_finsetProd fun e _ => (differentiableAt_const _).add ?_)
  unfold Rf yy
  split_ifs
  · have d : DifferentiableAt ℂ (fun s : ℂ => s * edgeW (fun v => Xi j a (φ v)) e / j) t :=
      (differentiableAt_id.mul_const _).div_const _
    exact (((differentiableAt_const (1:ℂ)).add d).mul d.neg.cexp).sub_const 1

lemma diff_int (k : (Fin N → ℝ) → ℂ) (ck : Continuous k) (B : ℝ) (kb : ∀ φ, ‖k φ‖ ≤ B) :
    DifferentiableOn ℂ (fun t => ∫ φ, Wt G S j a x d t φ * k φ ∂(Measure.pi fun _ => arc))
      (Metric.ball 0 T) := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  obtain ⟨C, hC⟩ := Wt_bound h
  refine differentiableOn_integral _ (fun _ => C * B) (integrable_const _)
    (fun t _ => ((cont_Wt h t).mul ck).aestronglyMeasurable)
    (fun φ t _ => ((diff_Wt (G := G) (S := S) t φ).mul_const _).differentiableWithinAt)
    (fun t ht φ => ?_)
  rw [mem_ball_zero_iff] at ht
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC t ht.le φ)
  rw [norm_mul]
  exact mul_le_mul (hC t ht.le φ) (kb φ) (norm_nonneg _) C0

lemma diff_H0 : DifferentiableOn ℂ (fun t => Hc G S j a x d t 0) (Metric.ball 0 T) := by
  have := diff_int h (fun _ => 1) continuous_const 1 (fun _ => by rw [norm_one])
  simpa only [mul_one, ← Hc_zero] using this

lemma diff_H1 (w : Fin N) : DifferentiableOn ℂ (fun t => H1 G S j a x d t w) (Metric.ball 0 T) :=
  diff_int h (fun φ => et S j a x d w (φ w)) ((cont_et h.b h.x1 h.hx h.hd w).comp (continuous_apply w))
    (cR Δ) (fun φ => et_le h.b h.x1 h.hx h.hd w _)

lemma deriv_Hc {t : ℂ} (ht : ‖t‖ ≤ T) (w : Fin N) :
    HasDerivAt (fun s : ℂ => Hc G S j a x d t (Pi.single w s)) (H1 G S j a x d t w) 0 := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  obtain ⟨C, hC⟩ := Wt_bound h
  have cR00 := cR0 Δ
  have ce : Continuous fun φ : Fin N → ℝ => et S j a x d w (φ w) :=
    (cont_et h.b h.x1 h.hx h.hd w).comp (continuous_apply w)
  have e : ∀ s : ℂ, Hc G S j a x d t (Pi.single w s)
      = ∫ φ, Wt G S j a x d t φ * cexp (s * et S j a x d w (φ w)) ∂(Measure.pi fun _ => arc) := by
    intro s
    rw [Hc_eq]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp [Pi.single_apply, ite_mul]
  simp only [e]
  have eb : ∀ s ∈ Metric.ball (0:ℂ) 1, ∀ φ : Fin N → ℝ,
      ‖cexp (s * et S j a x d w (φ w))‖ ≤ Real.exp (cR Δ) := by
    intro s hs φ
    rw [mem_ball_zero_iff] at hs
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.le).trans (et_le h.b h.x1 h.hx h.hd w _)
  have meas : ∀ s : ℂ, AEStronglyMeasurable
      (fun φ => Wt G S j a x d t φ * cexp (s * et S j a x d w (φ w))) (Measure.pi fun _ => arc) :=
    fun s => ((cont_Wt h t).mul (Complex.continuous_exp.comp (continuous_const.mul ce))).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := Measure.pi fun _ : Fin N => arc) (x₀ := (0:ℂ)) (s := Metric.ball 0 1)
    (F := fun s φ => Wt G S j a x d t φ * cexp (s * et S j a x d w (φ w)))
    (F' := fun s φ => Wt G S j a x d t φ * (cexp (s * et S j a x d w (φ w)) * et S j a x d w (φ w)))
    (bound := fun _ => C * (Real.exp (cR Δ) * cR Δ))
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall meas) ?_ ?_ ?_ (integrable_const _) ?_
  · refine key.2.congr_deriv ?_
    unfold H1
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp
  · refine (integrable_const (C * Real.exp (cR Δ))).mono' (meas 0) (Eventually.of_forall fun φ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hC t ht φ) (eb 0 (Metric.mem_ball_self one_pos) φ) (norm_nonneg _)
      ((norm_nonneg _).trans (hC t ht φ))
  · exact ((cont_Wt h t).mul ((Complex.continuous_exp.comp (continuous_const.mul ce)).mul
      ce)).aestronglyMeasurable
  · refine Eventually.of_forall fun φ s hs => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hC t ht φ) (mul_le_mul (eb s hs φ) (et_le h.b h.x1 h.hx h.hd w _)
      (norm_nonneg _) (Real.exp_pos _).le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      ((norm_nonneg _).trans (hC t ht φ))
  · refine Eventually.of_forall fun φ s _ => ?_
    have := (((hasDerivAt_id s).mul_const (et S j a x d w (φ w))).cexp).const_mul (Wt G S j a x d t φ)
    simpa only [id, one_mul] using this

/-- `H₁(0) = 0`: the reference product measure is centred. -/
lemma H1_zero (w : Fin N) : H1 G S j a x d 0 w = 0 := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  set f : Fin N → ℝ → ℂ := fun v φ => site S j a x d v φ * if v = w then et S j a x d w φ else 1 with hf
  have e : ∀ φ : Fin N → ℝ, Wt G S j a x d 0 φ * et S j a x d w (φ w) = ∏ v, f v (φ v) := by
    intro φ
    have r : ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a 0 e φ) = 1 := by
      refine prod_eq_one fun e _ => ?_
      have : Rf (GC G S) j a 0 e φ = 0 := by
        unfold Rf yy
        split_ifs <;> simp
      rw [this, add_zero]
    have p : ∏ v, f v (φ v) = (∏ v, site S j a x d v (φ v)) * et S j a x d w (φ w) := by
      simp only [hf, prod_mul_distrib]
      congr 1
      rw [Fintype.prod_eq_single w fun v hv => if_neg hv, if_pos rfl]
    unfold Wt
    rw [r, p, zero_div, zero_mul, Complex.exp_zero, mul_one, mul_one]
  unfold H1
  simp only [e]
  rw [integral_fintype_prod_eq_prod]
  refine prod_eq_zero (mem_univ w) ?_
  simp only [hf, if_true]
  exact site_eta h.b h.x1 h.hx h.hd w

variable {t : ℂ} (ht : ‖t‖ ≤ T) (W : WB Δ * (qq Δ K T * u) ≤ 1)
include ht W

lemma basics : I0 G S j a x d t ≠ 0 ∧ Hc G S j a x d t 0 ≠ 0
    ∧ I0 G S j a x d t * Hc G S j a x d t 0 = XiS G S j a x d t 0 := by
  have r := rep h ht W 0
  rw [mulVec_zero, zero_dotProduct, mul_zero, Complex.exp_zero, one_mul] at r
  have c := h.ctx ht W
  have ne : XiS G S j a x d t 0 ≠ 0 :=
    XiF_ne c (cont_R h t) 0 (fun v => by rw [Pi.zero_apply, norm_zero]; exact h.u0.le) ⟨0, h.N0⟩
  rw [← r] at ne
  exact ⟨left_ne_zero_of_mul ne, right_ne_zero_of_mul ne, r⟩

lemma H1_eq (w : Fin N) : H1 G S j a x d t w / Hc G S j a x d t 0 = Gu G S j a x d t w := by
  obtain ⟨n0, nH, r0⟩ := basics h ht W
  have c := h.ctx ht W
  have hR := cont_R (x := x) (d := d) h t
  set col : Fin N → ℂ := fun v => Xv G S j a x d t v w with hcol
  have gs : ∀ s : ℂ, Xv G S j a x d t *ᵥ Pi.single w s = (0 : Fin N → ℂ) + s • col := by
    intro s
    funext v
    rw [zero_add, Pi.smul_apply, smul_eq_mul, mulVec_single, hcol]
    simp [mul_comm]
  set k : ℂ := (1/2) * (col w * Vv S j a x d w) with hk
  have e : ∀ s : ℂ, Hc G S j a x d t (Pi.single w s)
      = (I0 G S j a x d t)⁻¹ * (cexp (k * s ^ 2) * XiS G S j a x d t ((0 : Fin N → ℂ) + s • col)) := by
    intro s
    have r := rep h ht W (Pi.single w s)
    rw [gs] at r
    have q : (1/2 : ℂ) * (((0 : Fin N → ℂ) + s • col) ⬝ᵥ (diagonal (Vv S j a x d) *ᵥ Pi.single w s))
        = k * s ^ 2 := by
      have : diagonal (Vv S j a x d) *ᵥ Pi.single w s = Pi.single w (Vv S j a x d w * s) := by
        funext v
        rw [mulVec_diagonal]
        by_cases hv : v = w
        · subst hv; simp
        · simp [hv]
      rw [this, dotProduct_single, zero_add, Pi.smul_apply, smul_eq_mul, hk]
      ring
    rw [q] at r
    rw [← r, inv_mul_cancel_left₀ n0]
  have d1 : HasDerivAt (fun s : ℂ => XiS G S j a x d t ((0 : Fin N → ℂ) + s • col))
      (∑ v, col v * Xi1 (Fm G S j a x d t) (Qm G S j a x d t) v 0) 0 := by
    have := XiF_deriv c hR 0 col 0
    rw [zero_smul, add_zero] at this
    exact this
  have d2 : HasDerivAt (fun s : ℂ => cexp (k * s ^ 2)) 0 0 := by
    have := (((hasDerivAt_id (0:ℂ)).pow 2).const_mul k).cexp
    simpa using this
  have d3 := (d2.mul d1).const_mul (I0 G S j a x d t)⁻¹
  have d4 : HasDerivAt (fun s : ℂ => Hc G S j a x d t (Pi.single w s))
      ((I0 G S j a x d t)⁻¹ * ∑ v, col v * Xi1 (Fm G S j a x d t) (Qm G S j a x d t) v 0) 0 := by
    refine (d3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [e, Pi.mul_apply]
    · simp
  have u1 := (deriv_Hc h ht w).unique d4
  have z : Hc G S j a x d t 0 = (I0 G S j a x d t)⁻¹ * XiS G S j a x d t 0 := by
    rw [← r0, inv_mul_cancel_left₀ n0]
  have X0 : XiS G S j a x d t 0 ≠ 0 := by rw [← r0]; exact mul_ne_zero n0 nH
  rw [u1, z, mul_div_mul_left _ _ (inv_ne_zero n0), sum_div]
  unfold Gu DgS Dg XiS
  refine sum_congr rfl fun v _ => ?_
  rw [mul_div_assoc]

lemma Xv_row (w : Fin N) : ∑ v, ‖Xv G S j a x d t w v‖ ≤ qq Δ K T
    ∧ ∑ v, ‖Xv G S j a x d t v w‖ ≤ qq Δ K T := by
  have m := h.mat ht
  have le : (K:ℝ) * (2 * T * cW Δ) ^ K + 2 ≤ qq Δ K T := by
    unfold qq
    have T1 := h.T1
    have W1 := cW1 Δ
    have T0 : 0 ≤ T := zero_le_one.trans T1
    have : 0 ≤ (K:ℝ) * (2 * T * cW Δ) ^ K + 2 := by
      have : 0 ≤ cW Δ := zero_le_one.trans W1
      positivity
    exact le_mul_of_one_le_right this (by linarith)
  exact ⟨(Xm_row m w).trans le, (Xm_col m w).trans le⟩

lemma Gu_le (w : Fin N) : ‖Gu G S j a x d t w‖ ≤ 32 / u ^ 2 := by
  have c := h.ctx ht W
  have hR := cont_R (x := x) (d := d) h t
  have u0 := h.u0
  have q0 : 0 ≤ qq Δ K T := zero_le_one.trans c.q1
  have qu : qq Δ K T * u ≤ 1 := (le_mul_of_one_le_left (mul_nonneg q0 u0.le) (WB1 Δ)).trans W
  have a : ‖Gu G S j a x d t w‖ ≤ qq Δ K T * (32 / u) := by
    unfold Gu
    refine (norm_sum_le _ _).trans ?_
    have : ∀ v, ‖Xv G S j a x d t v w * DgS G S j a x d t v‖ ≤ ‖Xv G S j a x d t v w‖ * (32 / u) := by
      intro v
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (Dg_le c hR v) (norm_nonneg _)
    refine (sum_le_sum fun v _ => this v).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (Xv_row h ht W w).2 (by positivity)
  refine a.trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ u0 (by positivity)]
  have := mul_le_mul_of_nonneg_left qu (show 0 ≤ 32 * u by positivity)
  nlinarith

/-- The two bounds in the variable `h`, at a given `t`. -/
lemma two_bounds {E : ℝ} (hE : ∀ w, ‖Gu G S j a x d t w‖ ≤ E) (E0' : 0 ≤ E) :
    (∀ hh : Fin N → ℂ, ‖Hc G S j a x d t hh‖ ≤ ‖Hc G S j a x d t 0‖ * Real.exp
        (E * (∑ v, ‖hh v‖)
          + (cW Δ * (qq Δ K T ^ 2 + 1) + CL (cK Δ) u * qq Δ K T ^ 2) * ∑ v, ‖hh v‖ ^ 2)) ∧
    (∀ hh : Fin N → ℂ, (∀ v, ‖hh v‖ ≤ u / (4 * qq Δ K T)) → ‖Hc G S j a x d t 0‖
      ≤ ‖Hc G S j a x d t hh‖ * Real.exp
        (E * (∑ v, ‖hh v‖)
          + (cW Δ * (qq Δ K T ^ 2 + 1) + 128 / u ^ 2 * qq Δ K T ^ 2) * ∑ v, ‖hh v‖ ^ 2)) := by
  obtain ⟨n0, nH, r0⟩ := basics h ht W
  have c := h.ctx ht W
  have hR := cont_R (x := x) (d := d) h t
  have u0 := h.u0
  have q1 := c.q1
  set q := qq Δ K T with hq
  have q0 : 0 ≤ q := zero_le_one.trans q1
  have I00 : 0 < ‖I0 G S j a x d t‖ := norm_pos_iff.2 n0
  have W00 : 0 ≤ cW Δ := zero_le_one.trans (cW1 Δ)
  -- facts on `g = X h`
  have facts : ∀ hh : Fin N → ℂ, ∀ g, g = Xv G S j a x d t *ᵥ hh →
      (∑ w, ‖g w‖ ^ 2 ≤ q ^ 2 * ∑ v, ‖hh v‖ ^ 2) ∧
      (|(∑ w, g w * DgS G S j a x d t w).re| ≤ E * ∑ v, ‖hh v‖) ∧
      (‖(1/2 : ℂ) * (g ⬝ᵥ (diagonal (Vv S j a x d) *ᵥ hh))‖
        ≤ cW Δ * (q ^ 2 + 1) * ∑ v, ‖hh v‖ ^ 2) := by
    intro hh g hg
    have s2 : ∑ w, ‖g w‖ ^ 2 ≤ q ^ 2 * ∑ v, ‖hh v‖ ^ 2 := by
      rw [hg]
      exact schur q0 (fun w => (Xv_row h ht W w).1) (fun w => (Xv_row h ht W w).2) hh
    refine ⟨s2, ?_, ?_⟩
    · have sw : ∑ w, g w * DgS G S j a x d t w = ∑ v, hh v * Gu G S j a x d t v := by
        rw [hg]
        unfold Gu mulVec dotProduct
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
      rw [sw]
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [norm_mul, mul_comm E]
      exact mul_le_mul_of_nonneg_left (hE v) (norm_nonneg _)
    · rw [norm_mul]
      have h2 : ‖(1/2 : ℂ)‖ ≤ 1 := by norm_num
      refine (mul_le_of_le_one_left (norm_nonneg _) h2).trans ?_
      have h3 : ‖g ⬝ᵥ (diagonal (Vv S j a x d) *ᵥ hh)‖ ≤ ∑ w, cW Δ * (‖g w‖ ^ 2 + ‖hh w‖ ^ 2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
        rw [mulVec_diagonal, norm_mul, norm_mul]
        have v := Vv_le h.b h.x1 h.hx h.hd w
        have p : ‖g w‖ * ‖hh w‖ ≤ ‖g w‖ ^ 2 + ‖hh w‖ ^ 2 := by
          nlinarith [sq_nonneg (‖g w‖ - ‖hh w‖), mul_nonneg (norm_nonneg (g w)) (norm_nonneg (hh w))]
        refine le_trans (le_of_eq (by ring : _ = ‖Vv S j a x d w‖ * (‖g w‖ * ‖hh w‖))) ?_
        exact mul_le_mul v p (mul_nonneg (norm_nonneg _) (norm_nonneg _)) W00
      refine h3.trans ?_
      rw [← mul_sum, sum_add_distrib, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ W00
      rw [add_mul, one_mul]
      exact add_le_add s2 le_rfl
  have norms : ∀ hh : Fin N → ℂ, ‖I0 G S j a x d t‖ * ‖Hc G S j a x d t hh‖
      = Real.exp (((1/2 : ℂ) * ((Xv G S j a x d t *ᵥ hh) ⬝ᵥ (diagonal (Vv S j a x d) *ᵥ hh))).re)
        * ‖XiS G S j a x d t (Xv G S j a x d t *ᵥ hh)‖ := by
    intro hh
    rw [← norm_mul, rep h ht W hh, norm_mul, Complex.norm_exp]
  have norm0 : ‖I0 G S j a x d t‖ * ‖Hc G S j a x d t 0‖ = ‖XiS G S j a x d t 0‖ := by
    rw [← norm_mul, r0]
  constructor
  · intro hh
    set g := Xv G S j a x d t *ᵥ hh with hg
    obtain ⟨s2, lin, quad⟩ := facts hh g hg
    refine le_of_mul_le_mul_left ?_ I00
    rw [norms hh, ← hg, ← mul_assoc, norm0]
    have a := all_bound c hR g ⟨0, h.N0⟩
    have CL0 : 0 ≤ CL (cK Δ) u := by
      have κ0 := cK0 Δ
      have L0 : 0 ≤ Real.log (8 / u ^ 3) := by
        refine Real.log_nonneg ?_
        rw [one_le_div (by positivity)]
        have := pow_le_one₀ (n := 3) u0.le h.u1
        linarith
      unfold CL; positivity
    refine (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 := (Complex.re_le_norm _).trans quad
    have h2 := (le_abs_self _).trans lin
    have h3 := mul_le_mul_of_nonneg_left s2 CL0
    unfold DgS at h2
    linear_combination h1 + h2 + h3
  · intro hh hs
    set g := Xv G S j a x d t *ᵥ hh with hg
    obtain ⟨s2, lin, quad⟩ := facts hh g hg
    have gb : ∀ w, ‖g w‖ ≤ u / 4 := by
      intro w
      have q00 : 0 < q := zero_lt_one.trans_le q1
      have : ‖g w‖ ≤ ∑ v, ‖Xv G S j a x d t w v‖ * (u / (4 * q)) := by
        rw [hg]
        change ‖∑ v, Xv G S j a x d t w v * hh v‖ ≤ _
        refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hs v) (norm_nonneg _)
      rw [← sum_mul] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (Xv_row h ht W w).1 (by positivity)).trans
        (le_of_eq ?_))
      rw [← hq]
      field_simp
    have sb := small_bound c hR g gb ⟨0, h.N0⟩
    have X0 : 0 < ‖XiS G S j a x d t 0‖ := by
      rw [← norm0]; exact mul_pos I00 (norm_pos_iff.2 nH)
    have Xg : 0 < ‖XiS G S j a x d t g‖ := by
      refine norm_pos_iff.2 (XiF_ne c hR g (fun v => (gb v).trans ?_) ⟨0, h.N0⟩)
      linarith
    have low : ‖XiS G S j a x d t 0‖ ≤ ‖XiS G S j a x d t g‖ * Real.exp
        (-(∑ w, g w * DgS G S j a x d t w).re + 128 / u ^ 2 * ∑ v, ‖g v‖ ^ 2) := by
      have := (neg_le_abs _).trans sb
      rw [← Real.log_le_log_iff X0 (mul_pos Xg (Real.exp_pos _)), Real.log_mul Xg.ne' (Real.exp_ne_zero _),
        Real.log_exp]
      unfold XiS DgS
      linarith
    refine le_of_mul_le_mul_left ?_ I00
    rw [norm0, ← mul_assoc, norms hh, ← hg]
    refine low.trans ?_
    have h1 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans quad)
    have h2 := (neg_le_abs _).trans lin
    have h3 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 128 / u ^ 2 by positivity)
    set P := ((1/2 : ℂ) * (g ⬝ᵥ (diagonal (Vv S j a x d) *ᵥ hh))).re with hP
    rw [mul_comm (Real.exp P), mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    linear_combination h1 + h2 + h3

end

/-! ## Large `j` -/

lemma ev_neg (C : ℝ) {e ε : ℝ} (he : e < 0) (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, C * (j:ℝ) ^ e ≤ ε := by
  have := ev_le C (c := -e) (ε := ε) (by linarith) hε
  simpa only [neg_neg] using this

end

end BoundedDegree.Local.Core.Shift
