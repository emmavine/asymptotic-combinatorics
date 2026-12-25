module

public import LargeDegrees.Box.Basic

@[expose] public section

/-!
# `XiBound`, lemma C, the representation in the box (`RepBox`) and the passage to the product box (`LocBox`)
-/

namespace LargeDegrees.Box

open MeasureTheory Matrix Finset BoundedDegree BoundedDegree.Local LargeDegrees.Spectral LargeDegrees.Constants
  LargeDegrees.Imported ProbabilityTheory Filter
open scoped Real ENNReal NNReal

noncomputable section

open scoped Classical

variable {N s d : ℕ} {H : SimpleGraph (Fin N)}

theorem xiBound : XiBound := by
  intro ω hω
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_sizes hω] with N h2
  intro s d hsN hd hsd H hH hsp
  have S := (h2 s d hsN hd hsd).1
  have n := S.num
  have hN : 0 < N := by have := S.N16; omega
  obtain ⟨D⟩ := exists_Diag S hH hsp
  have s0 := n.s0
  have N0 := n.N0
  have pos : ∀ i, 0 < (s : ℝ) + D.μ i := by
    intro i
    have h := D.pos n i
    have : (s : ℝ) + D.μ i = s * (1 + D.μ i / s) := by field_simp
    rw [this]; exact mul_pos s0 (by linarith)
  have hQ : Qm H s = cj D.U (fun i => s + D.μ i) := by
    rw [Qm, D.hA, ← cj_one D.h2, cj_smul, cj_add]; simp
  set G := cj D.U (fun i => 1 / ((s : ℝ) + D.μ i)) with hGdef
  set T := cj D.U (fun i => 1 / Real.sqrt (2 * ((s : ℝ) + D.μ i))) with hTdef
  have hG : Gᵀ = G := cj_transpose _
  have hQG : Qm H s * G = 1 := by
    rw [hQ, hGdef, cj_mul D.h1, ← cj_one D.h2]
    congr 1; funext i
    have := (pos i).ne'
    field_simp
  have hGQ : G * Qm H s = 1 := mul_eq_one_comm.1 hQG
  have hsq : ∀ i, Real.sqrt (2 * ((s : ℝ) + D.μ i)) * Real.sqrt (2 * ((s : ℝ) + D.μ i)) = 2 * ((s : ℝ) + D.μ i) :=
    fun i => Real.mul_self_sqrt (by linarith [pos i])
  have hsq0 : ∀ i, Real.sqrt (2 * ((s : ℝ) + D.μ i)) ≠ 0 := fun i =>
    (Real.sqrt_pos.2 (by linarith [pos i])).ne'
  have hT : Tᵀ = T := cj_transpose _
  have hTQ : Tᵀ * ((2 : ℝ) • Qm H s) * T = 1 := by
    rw [hT, hQ, hTdef, cj_smul, cj_mul D.h1, cj_mul D.h1, ← cj_one D.h2]
    congr 1; funext i
    have h0 := hsq0 i
    have q := hsq i
    generalize Real.sqrt (2 * ((s : ℝ) + D.μ i)) = y at h0 q ⊢
    field_simp
    linear_combination -q
  have hTT : T * T = (1 / 2 : ℝ) • G := by
    rw [hTdef, hGdef, cj_mul D.h1, cj_smul]
    congr 1; funext i
    rw [div_mul_div_comm, hsq, one_mul]
    have := (pos i).ne'
    field_simp
  have hXi := Xi_eq (H := H) S.d1 S.ds hT hTQ hTT
  have deg := degree_of hH
  have htr : (H.adjMatrix ℝ * H.adjMatrix ℝ).trace = s * N := by
    simp only [trace, diag_apply, SimpleGraph.adjMatrix_mul_self_apply_self, deg, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have s4 : 4 ≤ s := by
    have h : (4 : ℝ) ≤ s := by linarith [n.s1000]
    exact_mod_cast h
  obtain ⟨b1, b2, b3⟩ := sums deg hN s4 hsp n.rho0 (by linarith [n.rho8]) hG hQG hGQ htr
  set L : ℝ := (d : ℝ) / s * (1 - (d : ℝ) / s) with hL
  have hLL : LL s d = L := rfl
  have L0 : 0 < L := n.L0
  have L4 : L ≤ 1 / 4 := n.L4
  -- the sizes of the sums
  set m : ℝ := 2 / N + 4 * specT N / s with hm
  have m0 : 0 ≤ m := by have := n.rho0; positivity
  have N16 : (16 : ℝ) ≤ N := by exact_mod_cast S.N16
  have m1 : m ≤ 5 / 8 := by
    have a : 2 / (N : ℝ) ≤ 1 / 8 := by rw [div_le_div_iff₀ N0 (by norm_num)]; linarith
    have b : 4 * specT N / s ≤ 1 / 2 := by
      rw [div_le_iff₀ s0]; linarith [n.rho8]
    linarith
  have Ns : 0 ≤ (N : ℝ) / s := by positivity
  have small : (N : ℝ) * m ^ 2 / (2 * s) ≤ N / s := by
    have h := pow_le_pow_left₀ m0 m1 2
    have e : (N : ℝ) * m ^ 2 / (2 * s) = N / s * (m ^ 2 / 2) := by ring
    rw [e]
    exact mul_le_of_le_one_right Ns (by norm_num at h; linarith)
  have e2 : 2 * (N : ℝ) / s = 2 * (N / s) := by ring
  have A1 : |S1 H G| ≤ 3 * (N / s) := by
    have h := abs_le.1 (b1.trans small)
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have A2 : |S2 H G| ≤ 3 * (N / s) := by
    have h := abs_le.1 (b2.trans small)
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have A3 : |S3 H G| ≤ 5 * (N / s) := by
    have c : 9 * (N : ℝ) / s ^ 2 + 4 * N * m / s ≤ 4 * (N / s) := by
      have e : 9 * (N : ℝ) / s ^ 2 + 4 * N * m / s = N / s * (9 / s + 4 * m) := by field_simp
      rw [e, mul_comm 4 ((N : ℝ) / s)]
      refine mul_le_mul_of_nonneg_left ?_ Ns
      have : 9 / (s : ℝ) ≤ 1 := by rw [div_le_one s0]; linarith [n.s1000]
      linarith
    have h := abs_le.1 (b3.trans c)
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have c1 : |(1 - 6 * L) / (8 * L)| ≤ 1 / (8 * L) := by
    rw [abs_div, abs_of_pos (show 0 < 8 * L by positivity)]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
  have c2 : |(1 - 4 * L) / (24 * L)| ≤ 1 / (24 * L) := by
    rw [abs_div, abs_of_pos (show 0 < 24 * L by positivity)]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
  have A23 : |3 * S2 H G + 2 * S3 H G| ≤ 19 * (N / s) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num), abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have main : |Xi H s d| ≤ 7 / 6 * (N / (L * s)) := by
    rw [hXi]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul c1 A1 (abs_nonneg _) (by positivity))
      (mul_le_mul c2 A23 (abs_nonneg _) (by positivity))).trans (le_of_eq ?_)
    field_simp
    ring
  -- `N / (Λs) ≤ 2ω`
  have w1 := hω.one_le N
  have w0 : 0 < ω N := by linarith
  have h := lam_min hd hsd (show (0 : ℝ) < d by exact_mod_cast S.d1)
    (lt_of_lt_of_le (div_pos N0 w0) hsd)
  have e1 : (d : ℝ) + ((s : ℝ) - d) = s := by ring
  have e3 : L * s = d * ((s : ℝ) - d) / s := by rw [hL]; field_simp
  rw [e1, ← e3] at h
  have q : (N : ℝ) / (L * s) ≤ 2 * ω N := by
    rw [div_le_iff₀ (mul_pos L0 s0)]
    rw [div_div, div_le_iff₀ (by positivity)] at h
    linarith
  refine main.trans ?_
  linarith

/-! ### Lemma C -/

lemma integral_std' (f : (Fin N → ℝ) → ℂ) :
    ∫ x, f x ∂std (Fin N) = ((Real.sqrt (2 * π))⁻¹ ^ N : ℝ) * ∫ x, (Real.exp (-(x ⬝ᵥ x) / 2) : ℂ) * f x := by
  rw [std_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (by exact (Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : ∏ i, gaussianPDFReal 0 1 (x i) = (Real.sqrt (2 * π))⁻¹ ^ N * Real.exp (-(x ⬝ᵥ x) / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 2
    rw [dotProduct, ← sum_neg_distrib, sum_div]
    exact sum_congr rfl fun i _ => by ring
  dsimp only
  rw [ENNReal.toReal_ofReal (prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _), h, Complex.real_smul]
  push_cast
  ring

/-- **Lemma C.** Change of variables `x = T g` for complex measurable functions. -/
lemma gauss_change {M T : Matrix (Fin N) (Fin N) ℝ} (hT : Tᵀ * ((2 : ℝ) • M) * T = 1) (f : (Fin N → ℝ) → ℂ)
    (hf : Measurable f) :
    ∫ x, (Real.exp (-(x ⬝ᵥ M *ᵥ x)) : ℂ) * f x
      = (∫ x : Fin N → ℝ, Real.exp (-(x ⬝ᵥ M *ᵥ x)) : ℝ) * ∫ g, f (T *ᵥ g) ∂std (Fin N) := by
  have hdet : T.det ≠ 0 := fun h => by
    have := congrArg det hT
    rw [det_mul, det_mul, h, det_one, mul_zero] at this
    exact zero_ne_one this
  have hq : ∀ g : Fin N → ℝ, (T *ᵥ g) ⬝ᵥ M *ᵥ (T *ᵥ g) = (g ⬝ᵥ g) / 2 := by
    intro g
    have h : (T *ᵥ g) ⬝ᵥ ((2 : ℝ) • M) *ᵥ (T *ᵥ g) = g ⬝ᵥ (Tᵀ * ((2 : ℝ) • M) * T) *ᵥ g := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec g Tᵀ, vecMul_transpose]
    rw [hT, one_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
    linarith
  have cv : ∀ f : (Fin N → ℝ) → ℂ, Measurable f → ∫ g, f (T *ᵥ g) = ((|T.det|⁻¹ : ℝ) : ℂ) * ∫ x, f x := by
    intro f hf
    have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
    have h := integral_map (μ := (volume : Measure (Fin N → ℝ))) (φ := toLin' T)
      (LinearMap.continuous_of_finiteDimensional (toLin' T)).measurable.aemeasurable
      (f := f) hf.aestronglyMeasurable
    rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, Complex.real_smul] at h
    simpa only [toLin'_apply] using h.symm
  have cq : Measurable fun x : Fin N → ℝ => (Real.exp (-(x ⬝ᵥ M *ᵥ x)) : ℂ) := by
    refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (Continuous.neg ?_))).measurable
    exact continuous_id.dotProduct (LinearMap.continuous_of_finiteDimensional (toLin' M))
  have num := cv (fun x => (Real.exp (-(x ⬝ᵥ M *ᵥ x)) : ℂ) * f x) (cq.mul hf)
  have den := cv (fun x => (Real.exp (-(x ⬝ᵥ M *ᵥ x)) : ℂ)) cq
  simp only [hq, ← neg_div] at num den
  have one := integral_std' (N := N) fun _ => 1
  simp only [integral_const, probReal_univ, one_smul, mul_one] at one
  rw [den, integral_complex_ofReal] at one
  rw [integral_std' (fun g => f (T *ᵥ g)), num]
  have hd0 : ((|T.det|⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero (abs_ne_zero.2 hdet)
  linear_combination (∫ x, (Real.exp (-(x ⬝ᵥ M *ᵥ x)) : ℂ) * f x) * one

/-! ### The representation in the box -/

lemma Qm_dot (hH : IsRegular H s) (x : Fin N → ℝ) : x ⬝ᵥ Qm H s *ᵥ x = Qf H x := by
  have e : Qm H s = signless H s := rfl
  rw [e, quad_signless, Qf_eq hH]

/-- The sizes on the box: `|θ_a| ≤ 3M/√(Λs)`. -/
lemma theta_le (S : Sizes N s d) (hrow : ∀ a, ∑ b, |Tm H s a b| ≤ 3) {g : Fin N → ℝ} (hg : g ∈ boxC N)
    (a : Fin N) : |thetaOf H s d g a| ≤ 3 * Msz N / Real.sqrt (LL s d * s) := by
  have n := S.num
  have r0 : 0 < Real.sqrt (LL s d * s) := Real.sqrt_pos.2 n.Ls0
  have M0 : 0 ≤ Msz N := Real.rpow_nonneg n.N0.le _
  have h : |∑ b, Tm H s a b * g b| ≤ 3 * Msz N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ b, |Tm H s a b * g b| ≤ |Tm H s a b| * Msz N := fun b => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg b) (abs_nonneg _)
    refine (sum_le_sum fun b _ => this b).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow a) M0
  have e : thetaOf H s d g a = (Real.sqrt (LL s d * s))⁻¹ * ∑ b, Tm H s a b * g b := rfl
  rw [e, abs_mul, abs_of_pos (inv_pos.2 r0), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 r0.le)

lemma small_theta (S : Sizes N s d) : 3 * Msz N / Real.sqrt (LL s d * s) ≤ 1 / 4 := by
  have n := S.num
  have r0 : 0 < Real.sqrt (LL s d * s) := Real.sqrt_pos.2 n.Ls0
  have N0 := n.N0
  have N1 := n.N1
  have e14 : Real.sqrt (Real.sqrt N) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul N0.le]; norm_num
  have M : Msz N ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le N1 (by norm_num)
  have q : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (LL s d * s) := e14 ▸ Real.sqrt_le_sqrt n.Lsbig
  have h400 : (400 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
    have h := S.Lp
    have h4 := S.L4
    exact le_trans (by linarith) (h.trans (Real.rpow_le_rpow_of_exponent_le N1 (by norm_num)))
  set y := (N : ℝ) ^ ((1 : ℝ) / 8) with hy
  have y0 : 0 < y := Real.rpow_pos_of_pos N0 _
  have yy : y * y = (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [hy, ← Real.rpow_add N0]; norm_num
  rw [div_le_iff₀ r0]
  have h1 := mul_le_mul_of_nonneg_right (show 12 ≤ y by linarith) y0.le
  linarith

/-- `Y_e(g) = θ_u + θ_v`. -/
lemma Yv_eq {e : Sym2 (Fin N)} (he : e ∈ H.edgeSet) (g : Fin N → ℝ) :
    Yv H s d e g = esum (thetaOf H s d g) e := by
  rw [← inc_dot he, Yv, ell, thetaOf, smul_dotProduct, dotProduct_smul]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, Tm_symm]

lemma phi_eq_exp (S : Sizes N s d) {t : ℝ} (ht : |t| ≤ 1) :
    phi ((d : ℝ) / s) t
      = Complex.exp (((-(LL s d / 2 * t ^ 2) : ℝ) : ℂ) + ((-(c3 s d * t ^ 3) : ℝ) : ℂ) * Complex.I + vfun s d t) := by
  have n := S.num
  have h0 : phi ((d : ℝ) / s) t ≠ 0 := by
    have h : ‖phi ((d : ℝ) / s) t‖ = psi ((d : ℝ) / s) t := by rw [phi, norm_mul, norm_circ, mul_one, psi]
    rw [← norm_pos_iff, h]
    exact lt_of_lt_of_le (Real.exp_pos _) (exp_le_psi n.l0.le n.l1.le ht)
  conv_lhs => rw [← Complex.exp_log h0]
  congr 1
  rw [vfun]; push_cast; ring

lemma measurable_Phi3 (H : SimpleGraph (Fin N)) (s d : ℕ) : Measurable (Phi3 H s d) := by
  unfold Phi3 Yv
  exact (continuous_const.mul (continuous_finsetSum _ fun e _ =>
    ((continuous_const.dotProduct continuous_id : Continuous fun g => ell H s d e ⬝ᵥ g).pow 3))).measurable

lemma measurable_Vbox (H : SimpleGraph (Fin N)) (s d : ℕ) : Measurable (Vbox H s d) := by
  unfold Vbox
  refine Finset.measurable_sum _ fun e _ => ?_
  have hY : Measurable fun g => Yv H s d e g := by
    unfold Yv
    exact (continuous_const.dotProduct continuous_id).measurable
  have hphi : Continuous (phi ((d : ℝ) / s)) := by
    unfold phi
    exact (continuous_const.add (continuous_const.mul continuous_circ)).mul
      (continuous_circ.comp (continuous_const.mul continuous_id).neg)
  have hv : Measurable (vfun s d) := by
    unfold vfun
    refine ((Complex.measurable_log.comp hphi.measurable).add ?_).add ?_
    · exact (Complex.continuous_ofReal.comp (by fun_prop)).measurable
    · exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).measurable
  exact hv.comp hY

lemma measurableSet_boxC (N : ℕ) : MeasurableSet (boxC N) := by
  have : boxC N = ⋂ a, {g : Fin N → ℝ | |g a| ≤ Msz N} := by ext; simp [boxC]
  rw [this]
  exact MeasurableSet.iInter fun a => measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const

lemma continuous_gof (H : SimpleGraph (Fin N)) (s d : ℕ) :
    Continuous fun θ : Fin N → ℝ => Real.sqrt (LL s d * s) • (Ti H s *ᵥ θ) := by
  have h : Continuous fun θ : Fin N → ℝ => Ti H s *ᵥ θ :=
    LinearMap.continuous_of_finiteDimensional (toLin' (Ti H s))
  exact h.const_smul (Real.sqrt (LL s d * s))

lemma measurableSet_Bbox (H : SimpleGraph (Fin N)) (s d : ℕ) : MeasurableSet (Bbox H s d) :=
  (continuous_gof H s d).measurable (measurableSet_boxC N)

/-- The two changes of variables are inverse to each other. -/
lemma theta_gof (D : Diag H s) (n : Num N s d) (θ : Fin N → ℝ) :
    thetaOf H s d (Real.sqrt (LL s d * s) • (Ti H s *ᵥ θ)) = θ := by
  have r0 : Real.sqrt (LL s d * s) ≠ 0 := (Real.sqrt_pos.2 n.Ls0).ne'
  rw [thetaOf, mulVec_smul, smul_smul, inv_mul_cancel₀ r0, one_smul, mulVec_mulVec, (D.TTi n).1, one_mulVec]

lemma gof_theta (D : Diag H s) (n : Num N s d) (g : Fin N → ℝ) :
    Real.sqrt (LL s d * s) • (Ti H s *ᵥ thetaOf H s d g) = g := by
  have r0 : Real.sqrt (LL s d * s) ≠ 0 := (Real.sqrt_pos.2 n.Ls0).ne'
  rw [thetaOf, mulVec_smul, smul_smul, mul_inv_cancel₀ r0, one_smul, mulVec_mulVec, (D.TTi n).2, one_mulVec]

/-- `T' = (Λs)^(-1/2) T` normalises the form `(Λ/2) (sI + A)`. -/
lemma normalise (D : Diag H s) (n : Num N s d) :
    ((Real.sqrt (LL s d * s))⁻¹ • Tm H s)ᵀ * ((2 : ℝ) • ((LL s d / 2) • Qm H s))
      * ((Real.sqrt (LL s d * s))⁻¹ • Tm H s) = 1 := by
  set r := Real.sqrt (LL s d * s) with hr
  have r0 : r ≠ 0 := (Real.sqrt_pos.2 n.Ls0).ne'
  have rr : r * r = LL s d * s := Real.mul_self_sqrt n.Ls0.le
  have e : r⁻¹ * (LL s d * (r⁻¹ * s)) = 1 := by
    field_simp
    rw [pow_two, rr]
  have fin : ∀ c : ℝ, c = 1 → c • (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := fun c h => by rw [h, one_smul]
  rw [transpose_smul, Tm_symm, smul_smul, show (2 : ℝ) * (LL s d / 2) = LL s d by ring]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [D.TQT n, smul_smul]
  refine fin _ ?_
  rw [← e]; ring

set_option maxHeartbeats 1600000 in
theorem repBox : RepBox := by
  intro ω hω
  obtain ⟨N₁, h1⟩ := rowBound ω hω
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop N₁, eventually_sizes hω] with N n1 h2
  intro s d hsN hd hsd H hHm hsp
  have S := (h2 s d hsN hd hsd).1
  have n := S.num
  have hrow := h1 N n1 s d hsN hd hsd H hHm hsp
  obtain ⟨D⟩ := exists_Diag S hHm hsp
  have hH : IsRegular H s := mem_regs.1 hHm
  set l : ℝ := (d : ℝ) / s with hl
  set F : (Fin N → ℝ) → ℂ := fun g => (boxC N).indicator
    (fun g => Complex.exp ((Phi3 H s d g : ℂ) * Complex.I + Vbox H s d g)) g with hF
  have Fm : Measurable F := by
    refine Measurable.indicator ?_ (measurableSet_boxC N)
    exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp (measurable_Phi3 H s d)).mul_const _).add
      (measurable_Vbox H s d))
  set gof : (Fin N → ℝ) → (Fin N → ℝ) := fun θ => Real.sqrt (LL s d * s) • (Ti H s *ᵥ θ) with hgof
  have key : ∀ θ, (Bbox H s d).indicator (Fint H l) θ
      = (Real.exp (-(θ ⬝ᵥ ((LL s d / 2) • Qm H s) *ᵥ θ)) : ℂ) * F (gof θ) := by
    intro θ
    by_cases hθ : θ ∈ Bbox H s d
    swap
    · have : gof θ ∉ boxC N := hθ
      rw [Set.indicator_of_notMem hθ, hF]
      simp only [Set.indicator_of_notMem this, mul_zero]
    have hg : gof θ ∈ boxC N := hθ
    rw [Set.indicator_of_mem hθ, hF]
    simp only [Set.indicator_of_mem hg]
    have eθ : thetaOf H s d (gof θ) = θ := theta_gof D n θ
    have Y : ∀ e ∈ H.edgeFinset, Yv H s d e (gof θ) = esum θ e := fun e he => by
      rw [Yv_eq (SimpleGraph.mem_edgeFinset.1 he), eθ]
    have hb : ∀ a, |θ a| ≤ 1 / 4 := fun a => by
      have h := theta_le S hrow hg a
      rw [eθ] at h
      exact h.trans (small_theta S)
    have each : ∀ e ∈ H.edgeFinset, phi l (esum θ e) = Complex.exp
        (((-(LL s d / 2 * esum θ e ^ 2) : ℝ) : ℂ) + ((-(c3 s d * esum θ e ^ 3) : ℝ) : ℂ) * Complex.I
          + vfun s d (esum θ e)) := by
      intro e _
      refine phi_eq_exp S ?_
      induction e using Sym2.ind with
      | _ a b =>
        rw [esum_mk]
        exact (abs_add_le _ _).trans (by linarith [hb a, hb b])
    rw [Fint, prod_congr rfl each, ← Complex.exp_sum, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have q : θ ⬝ᵥ ((LL s d / 2) • Qm H s) *ᵥ θ = LL s d / 2 * ∑ e ∈ H.edgeFinset, esum θ e ^ 2 := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Qm_dot hH, Qf]
    have p : Phi3 H s d (gof θ) = ∑ e ∈ H.edgeFinset, -(c3 s d * esum θ e ^ 3) := by
      rw [Phi3, mul_sum]
      exact sum_congr rfl fun e he => by rw [Y e he]; ring
    have v : Vbox H s d (gof θ) = ∑ e ∈ H.edgeFinset, vfun s d (esum θ e) :=
      sum_congr rfl fun e he => by rw [Y e he]
    rw [q, p, v, sum_add_distrib, sum_add_distrib, mul_sum, ← sum_neg_distrib]
    push_cast
    rw [sum_mul]
    ring
  have gm : (∫ x : Fin N → ℝ, Real.exp (-(x ⬝ᵥ ((LL s d / 2) • Qm H s) *ᵥ x))) = Gm H (LL s d) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Qm_dot hH]
  rw [← integral_indicator (measurableSet_Bbox H s d)]
  simp_rw [key]
  have mF : Measurable fun θ => F (gof θ) := Fm.comp (continuous_gof H s d).measurable
  rw [gauss_change (normalise D n) (fun θ => F (gof θ)) mF, gm, boxInt, ← integral_indicator (measurableSet_boxC N)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have e : ((Real.sqrt (LL s d * s))⁻¹ • Tm H s) *ᵥ g = thetaOf H s d g := by rw [smul_mulVec, thetaOf]
  dsimp only
  rw [e, hgof]
  simp only [gof_theta D n]
  rfl

/-! ### The passage to the product box -/

lemma gauss_tail {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x | t ≤ x} ≤ Real.exp (-t ^ 2 / 2) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) t ht
    (integrable_exp_mul_gaussianReal t)
  rw [mgf_id_gaussianReal] at h
  refine h.trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1; simp; ring

lemma gauss_tail2 {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x | t < |x|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  have h1 := gauss_tail ht
  have h2 : (gaussianReal 0 1).real {x | x ≤ -t} ≤ Real.exp (-t ^ 2 / 2) := by
    have e : (gaussianReal 0 1).real {x | x ≤ -t} = (gaussianReal 0 1).real {x | t ≤ x} := by
      have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
        rw [gaussianReal_map_neg, neg_zero]
      have pre : {x : ℝ | x ≤ -t} = (fun x => -x) ⁻¹' Set.Ici t := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_setOf_eq]
        constructor <;> intro <;> linarith
      have ic : {x : ℝ | t ≤ x} = Set.Ici t := rfl
      rw [pre, ic, ← map_measureReal_apply measurable_neg measurableSet_Ici, hm]
    rw [e]; exact h1
  have sub : {x : ℝ | t < |x|} ⊆ {x | t ≤ x} ∪ {x | x ≤ -t} := by
    intro x hx
    rcases lt_abs.1 (show t < |x| from hx) with h | h
    · exact Or.inl h.le
    · exact Or.inr (by show x ≤ -t; linarith)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- `P(g ∉ C_M) ≤ 2N e^(-M²/2)`. -/
lemma std_box_compl (N : ℕ) : (std (Fin N)).real (boxC N)ᶜ ≤ N * (2 * Real.exp (-(Msz N) ^ 2 / 2)) := by
  have M0 : 0 ≤ Msz N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have sub : (boxC N)ᶜ ⊆ ⋃ a ∈ (univ : Finset (Fin N)), (Function.eval a) ⁻¹' {x : ℝ | Msz N < |x|} := by
    intro g hg
    have : ¬∀ a, |g a| ≤ Msz N := hg
    push Not at this
    obtain ⟨a, ha⟩ := this
    exact Set.mem_biUnion (mem_univ a) ha
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have each : ∀ a : Fin N, (std (Fin N)).real ((Function.eval a) ⁻¹' {x : ℝ | Msz N < |x|})
      ≤ 2 * Real.exp (-(Msz N) ^ 2 / 2) := by
    intro a
    have hmp := measurePreserving_eval (μ := fun _ : Fin N => gaussianReal 0 1) a
    have ms : MeasurableSet {x : ℝ | Msz N < |x|} := measurableSet_lt measurable_const measurable_norm
    have e : (std (Fin N)).real ((Function.eval a) ⁻¹' {x : ℝ | Msz N < |x|})
        = (gaussianReal 0 1).real {x | Msz N < |x|} := by
      rw [measureReal_def, measureReal_def, std, hmp.measure_preimage ms.nullMeasurableSet]
    rw [e]; exact gauss_tail2 M0
  refine (sum_le_sum fun a _ => each a).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma cubeM_eq (N : ℕ) : cubeM N = volume.restrict (Imported.cube N) := by
  rw [cubeM, Imported.cube, volume_pi, Measure.restrict_pi_pi]
  rfl

set_option maxHeartbeats 1600000 in
theorem locBox : LocBox := by
  intro ω hω
  obtain ⟨N₁, h1⟩ := rowBound ω hω
  obtain ⟨N₂, h3⟩ := localisation ω hω (ε := 1 / 100) (by norm_num) (by norm_num)
  refine eventually_atTop.1 ?_
  have big : ∀ᶠ N : ℕ in atTop, 100 ≤ (N : ℝ) ^ ((1 : ℝ) / 200) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂, eventually_sizes hω, big] with N n1 n2 h2 hbig
  intro s d hsN hd hsd H hHm hsp _
  have S := (h2 s d hsN hd hsd).1
  have n := S.num
  have hrow := h1 N n1 s d hsN hd hsd H hHm hsp
  obtain ⟨D⟩ := exists_Diag S hHm hsp
  have hH : IsRegular H s := mem_regs.1 hHm
  obtain ⟨-, -, -, hloc⟩ := h3 N n2 s d hd hsd H hHm hsp
  have N0 := n.N0
  have N1 := n.N1
  have hN : 0 < N := by exact_mod_cast N0
  set l : ℝ := (d : ℝ) / s with hl
  set a : ℝ := (N : ℝ) ^ (-1 / 2 + 1 / 100 : ℝ) with ha
  have a0 : 0 ≤ a := Real.rpow_nonneg N0.le _
  set G := Gm H (LL s d) with hG
  have hLam : Lam s d = LL s d := rfl
  have G0 : 0 ≤ G := by rw [hG]; exact integral_nonneg fun _ => (Real.exp_pos _).le
  have a14 : a ≤ 1 / 4 := by
    have h : a ≤ ((N : ℝ) ^ ((1 : ℝ) / 200))⁻¹ := by
      rw [← Real.rpow_neg N0.le]
      exact Real.rpow_le_rpow_of_exponent_le N1 (by norm_num)
    refine h.trans ?_
    rw [one_div (4 : ℝ)]
    exact inv_anti₀ (by norm_num) (by linarith)
  -- the two sets
  set A := box0 N a with hA
  set B := Bbox H s d with hB
  have Am : MeasurableSet A := measurableSet_box0 a
  have Bm : MeasurableSet B := measurableSet_Bbox H s d
  have Bθ : ∀ θ ∈ B, ∀ v, |θ v| ≤ 1 / 4 := by
    intro θ hθ v
    have h := theta_le S hrow (g := Real.sqrt (LL s d * s) • (Ti H s *ᵥ θ)) hθ v
    rw [theta_gof D n] at h
    exact h.trans (small_theta S)
  have pi3 := Real.pi_gt_three
  have Bcube : B ⊆ Imported.cube N := by
    intro θ hθ v _
    have := abs_le.1 (Bθ θ hθ v)
    exact ⟨by linarith, by linarith⟩
  have hint : Integrable (Fint H l) (cubeM N) := integrable_Fint H n.l0.le n.l1.le
  have eB : (∫ θ in B, Fint H l θ) = ∫ θ in B, Fint H l θ ∂cubeM N := by
    rw [cubeM_eq, Measure.restrict_restrict Bm, Set.inter_eq_left.2 Bcube]
  rw [eB]
  have split : (∫ θ in A, Fint H l θ ∂cubeM N) - ∫ θ in B, Fint H l θ ∂cubeM N
      = (∫ θ in A \ B, Fint H l θ ∂cubeM N) - ∫ θ in B \ A, Fint H l θ ∂cubeM N := by
    rw [← integral_inter_add_sdiff Bm (hint.integrableOn (s := A)),
      ← integral_inter_add_sdiff Am (hint.integrableOn (s := B)), Set.inter_comm B A]
    ring
  rw [split]
  refine (norm_sub_le _ _).trans ?_
  have toReal : ∀ X : Set (Fin N → ℝ), ∀ c : ℝ, 0 ≤ c → ∫⁻ θ in X, fE H l θ ∂cubeM N ≤ ENNReal.ofReal c →
      ‖∫ θ in X, Fint H l θ ∂cubeM N‖ ≤ c := by
    intro X c c0 h
    have h2' : ‖∫ θ in X, Fint H l θ ∂cubeM N‖ ≤ ∫ θ in X, fmod H l θ ∂cubeM N := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [norm_Fint]
    have h3' : ∫ θ in X, fmod H l θ ∂cubeM N = (∫⁻ θ in X, fE H l θ ∂cubeM N).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun θ => fmod_nonneg H l θ)
        (continuous_fmod H l).aestronglyMeasurable
    have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal c0] at h5
    exact h2'.trans (h3' ▸ h5)
  -- `B \ A` is far from the two boxes
  have far : ‖∫ θ in B \ A, Fint H l θ ∂cubeM N‖ ≤ Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 100)) * G := by
    refine toReal _ _ (mul_nonneg (Real.exp_pos _).le G0) ?_
    refine le_trans (lintegral_mono_set ?_) hloc
    rintro θ ⟨hθB, hθA⟩
    rw [Set.mem_compl_iff, Set.mem_union, not_or]
    refine ⟨hθA, fun h => ?_⟩
    have h1' := h ⟨0, hN⟩
    have h2' := Bθ θ hθB ⟨0, hN⟩
    linarith
  -- `A \ B` has Gaussian coordinates outside the box
  have Qm' : ∀ x : Fin N → ℝ, x ⬝ᵥ ((LL s d / 2) • Qm H s) *ᵥ x = LL s d / 2 * Qf H x := fun x => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Qm_dot hH]
  have gm : (∫ x : Fin N → ℝ, Real.exp (-(x ⬝ᵥ ((LL s d / 2) • Qm H s) *ᵥ x))) = G := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Qm']
  set E : ℝ := (N : ℝ) ^ ((1 : ℝ) / 25) with hE
  have pointwise : ∀ θ ∈ A, fmod H l θ ≤ Real.exp E * Real.exp (-(LL s d / 2 * Qf H θ)) := by
    intro θ hθ
    have L0 := n.L0
    have L4 := n.L4
    have each : ∀ e ∈ H.edgeFinset, esum θ e ^ 2 / 2 - 5 / 96 * (2 * a) ^ 4 ≤ 1 - Real.cos (esum θ e) := by
      intro e _
      have hy : |esum θ e| ≤ 2 * a := by
        induction e using Sym2.ind with
        | _ u v =>
          rw [esum_mk]
          exact (abs_add_le _ _).trans (by linarith [hθ u, hθ v])
      have h := abs_le.1 (Real.cos_bound (x := esum θ e) (hy.trans (by linarith)))
      have h4 := pow_le_pow_left₀ (abs_nonneg _) hy 4
      linarith [h.2]
    have card : (H.edgeFinset.card : ℝ) = s * N / 2 := card_edges (degree_of hHm)
    have sum := sum_le_sum each
    rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, card] at sum
    refine (fmod_le_exp H θ).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have eL : l * (1 - l) = LL s d := rfl
    rw [eL]
    have h := mul_le_mul_of_nonneg_left sum L0.le
    have err : LL s d * (s * N / 2 * (5 / 96 * (2 * a) ^ 4)) ≤ E := by
      have sN : (s : ℝ) ≤ N := by exact_mod_cast S.sN
      have e1 : (N : ℝ) * N * a ^ 4 = E := by
        have a4 : a ^ 4 = (N : ℝ) ^ ((-1 / 2 + 1 / 100) * (4 : ℕ) : ℝ) := by
          rw [ha, ← Real.rpow_mul_natCast N0.le]
        have n2 : (N : ℝ) * N = (N : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two, pow_two]
        rw [a4, n2, ← Real.rpow_add N0, hE]
        norm_num
      have h1' : LL s d * s ≤ 1 / 4 * N := mul_le_mul L4 sN n.s0.le (by norm_num)
      have h2' := mul_le_mul_of_nonneg_right h1' (show 0 ≤ (N : ℝ) * (a ^ 4) by positivity)
      have E0 : 0 ≤ E := Real.rpow_nonneg N0.le _
      have e2 : LL s d * (s * N / 2 * (5 / 96 * (2 * a) ^ 4)) = 5 / 12 * (LL s d * s * (N * a ^ 4)) := by ring
      have e3 : 1 / 4 * (N : ℝ) * (N * a ^ 4) = E / 4 := by rw [← e1]; ring
      rw [e2]; linarith
    unfold Qf
    linarith
  have near : ‖∫ θ in A \ B, Fint H l θ ∂cubeM N‖
      ≤ Real.exp E * (N * (2 * Real.exp (-(Msz N) ^ 2 / 2))) * G := by
    set c : ℝ := Real.exp E * (N * (2 * Real.exp (-(Msz N) ^ 2 / 2))) * G with hc
    have c0 : 0 ≤ c := mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg N0.le (mul_nonneg zero_le_two (Real.exp_pos _).le))) G0
    refine toReal _ _ c0 ?_
    set w : (Fin N → ℝ) → ℝ := fun θ => Real.exp (-(LL s d / 2 * Qf H θ)) with hw
    have wint : Integrable w := integrable_Gm hH hN hsp n.rho0 (by linarith [n.rho8, n.s0]) n.L0
    set gof : (Fin N → ℝ) → (Fin N → ℝ) := fun θ => Real.sqrt (LL s d * s) • (Ti H s *ᵥ θ) with hgof
    have gm' : Measurable gof := (continuous_gof H s d).measurable
    have Bc : MeasurableSet Bᶜ := Bm.compl
    have mass : ∫ θ in Bᶜ, w θ = G * (std (Fin N)).real (boxC N)ᶜ := by
      set F : (Fin N → ℝ) → ℂ := fun θ => (boxC N)ᶜ.indicator (fun _ => (1 : ℂ)) (gof θ) with hF
      have Fm : Measurable F := (measurable_const.indicator (measurableSet_boxC N).compl).comp gm'
      have h := gauss_change (normalise D n) F Fm
      rw [gm] at h
      have lhs : (∫ x, (Real.exp (-(x ⬝ᵥ ((LL s d / 2) • Qm H s) *ᵥ x)) : ℂ) * F x)
          = ((∫ θ in Bᶜ, w θ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal, ← integral_indicator Bc]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [Qm']
        by_cases hx : x ∈ B
        · have h1' : gof x ∉ (boxC N)ᶜ := fun h => h hx
          rw [Set.indicator_of_notMem (show x ∉ Bᶜ from fun h => h hx), hF]
          simp only [Set.indicator_of_notMem h1', mul_zero]
        · have h1' : gof x ∈ (boxC N)ᶜ := hx
          rw [Set.indicator_of_mem (show x ∈ Bᶜ from hx), hF]
          simp only [Set.indicator_of_mem h1', mul_one, hw]
      have rhs : (∫ g, F (((Real.sqrt (LL s d * s))⁻¹ • Tm H s) *ᵥ g) ∂std (Fin N))
          = ((std (Fin N)).real (boxC N)ᶜ : ℂ) := by
        have e : ∀ g, F (((Real.sqrt (LL s d * s))⁻¹ • Tm H s) *ᵥ g)
            = (boxC N)ᶜ.indicator (fun _ => (1 : ℂ)) g := by
          intro g
          have e' : ((Real.sqrt (LL s d * s))⁻¹ • Tm H s) *ᵥ g = thetaOf H s d g := by rw [smul_mulVec, thetaOf]
          rw [hF, e']
          simp only [hgof, gof_theta D n]
        simp_rw [e]
        rw [integral_indicator_const _ (measurableSet_boxC N).compl, Complex.real_smul, mul_one]
      rw [lhs, rhs] at h
      exact_mod_cast h
    have le1 : ∫⁻ θ in A \ B, fE H l θ ∂cubeM N ≤ ENNReal.ofReal (∫ θ in Bᶜ, Real.exp E * w θ) := by
      have mono : cubeM N ≤ volume := by rw [cubeM_eq]; exact Measure.restrict_le_self
      rw [ofReal_integral_eq_lintegral_ofReal (wint.const_mul _).integrableOn
        (ae_of_all _ fun θ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      refine le_trans (setLIntegral_mono_ae' (Am.diff Bm) (g := fun θ => ENNReal.ofReal (Real.exp E * w θ))
        (ae_of_all _ fun θ (hθ : θ ∈ A \ B) => ENNReal.ofReal_le_ofReal (pointwise θ hθ.1))) ?_
      exact lintegral_mono' (Measure.restrict_mono (show A \ B ⊆ Bᶜ from fun θ hθ => hθ.2) mono) le_rfl
    refine le1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [integral_const_mul, mass, hc]
    have h := mul_le_mul_of_nonneg_left (std_box_compl N) (mul_nonneg (Real.exp_pos E).le G0)
    linarith
  -- sum of the two errors
  refine (add_le_add near far).trans ?_
  set y := (N : ℝ) ^ ((1 : ℝ) / 200) with hy
  have p : ∀ k : ℕ, y ^ k = (N : ℝ) ^ ((k : ℝ) / 200) := fun k => by
    rw [hy, ← Real.rpow_mul_natCast N0.le, one_div_mul_eq_div]
  have e2 : (N : ℝ) ^ ((1 : ℝ) / 100) = y ^ 2 := by rw [p]; norm_num
  have e8 : E = y ^ 8 := by rw [p, hE]; norm_num
  have eM : Msz N ^ 2 = y ^ 10 := by
    rw [p, Msz, ← Real.rpow_mul_natCast N0.le]; norm_num
  have y100 : 100 ≤ y := hbig
  have y1 : (1 : ℝ) ≤ y := by linarith
  have NL : (N : ℝ) ≤ Real.exp y := by
    have h : Real.log N ≤ y := by
      have h1' : 100 * Real.log N ≤ (N : ℝ) ^ ((1 : ℝ) / 1000) := S.Lp
      have h2' : (N : ℝ) ^ ((1 : ℝ) / 1000) ≤ y := Real.rpow_le_rpow_of_exponent_le N1 (by norm_num)
      have := S.L4
      linarith
    calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log N0).symm
      _ ≤ Real.exp y := Real.exp_le_exp.2 h
  have y2 : y * 100 ≤ y ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left y100 (by linarith)
  have y8 : y ^ 2 ≤ y ^ 8 := pow_le_pow_right₀ y1 (by norm_num)
  have y10 : y ^ 8 * 10000 ≤ y ^ 10 := by
    have h : (10000 : ℝ) ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) y100 2
      norm_num at this ⊢; exact this
    rw [show y ^ 10 = y ^ 8 * y ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have t1 : Real.exp E * (N * (2 * Real.exp (-(Msz N) ^ 2 / 2))) ≤ Real.exp (-y - 1) := by
    have h : Real.exp E * (N * (2 * Real.exp (-(Msz N) ^ 2 / 2)))
        ≤ Real.exp E * (Real.exp y * (Real.exp 1 * Real.exp (-(Msz N) ^ 2 / 2))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul NL (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
    refine h.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [e8, eM]
    linarith
  have t2 : Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 100)) ≤ Real.exp (-y - 1) := by
    refine Real.exp_le_exp.2 ?_
    rw [e2]; linarith
  have t3 : 2 * Real.exp (-y - 1) ≤ Real.exp (-y) := by
    have h := mul_le_mul_of_nonneg_right two (Real.exp_pos (-y - 1)).le
    rw [← Real.exp_add] at h
    rwa [show 1 + (-y - 1) = -y by ring] at h
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) G0

end

end LargeDegrees.Box
