module

public import BoundedDegree.Local.Zones.Bulk

@[expose] public section

/-!
# `KStep` (§ 9): the two zones carry the integral
-/

namespace BoundedDegree.Local.Zones

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree.Local BoundedDegree.Local.Polymers
  Filter
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ}

/-! ## The rotation by `π` -/

def rot (φ : ℝ) : ℝ := if φ ≤ π then φ + π else φ - π

lemma measurable_rot : Measurable rot :=
  Measurable.ite measurableSet_Iic (measurable_id.add_const π) (measurable_id.sub_const π)

lemma circ_rot (φ : ℝ) : circ (rot φ) = -circ φ := by
  unfold rot circ
  split_ifs
  · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  · rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

lemma mp_rot : MeasurePreserving rot arc arc := by
  refine ⟨measurable_rot, ?_⟩
  have π0 := Real.pi_pos
  have split : arc = volume.restrict (Set.Ioc 0 π) + volume.restrict (Set.Ioc π (2 * π)) := by
    unfold arc
    rw [← Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Set.Ioc_union_Ioc_eq_Ioc π0.le (by linarith)]
  have m1 : (volume.restrict (Set.Ioc 0 π)).map rot = volume.restrict (Set.Ioc π (2 * π)) := by
    have e : rot =ᵐ[volume.restrict (Set.Ioc 0 π)] fun φ => φ + π := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun φ hφ => ?_
      unfold rot; rw [if_pos hφ.2]
    rw [Measure.map_congr e]
    have := (measurePreserving_add_right volume π).restrict_preimage (s := Set.Ioc π (2 * π)) measurableSet_Ioc
    have p : (fun φ => φ + π) ⁻¹' Set.Ioc π (2 * π) = Set.Ioc 0 π := by
      rw [Set.preimage_add_const_Ioc]; congr 1 <;> ring
    rw [p] at this
    exact this.map_eq
  have m2 : (volume.restrict (Set.Ioc π (2 * π))).map rot = volume.restrict (Set.Ioc 0 π) := by
    have e : rot =ᵐ[volume.restrict (Set.Ioc π (2 * π))] fun φ => φ + -π := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun φ hφ => ?_
      unfold rot; rw [if_neg (not_le.2 hφ.1), sub_eq_add_neg]
    rw [Measure.map_congr e]
    have := (measurePreserving_add_right volume (-π)).restrict_preimage (s := Set.Ioc 0 π) measurableSet_Ioc
    have p : (fun φ => φ + -π) ⁻¹' Set.Ioc 0 π = Set.Ioc π (2 * π) := by
      rw [Set.preimage_add_const_Ioc]; congr 1 <;> ring
    rw [p] at this
    exact this.map_eq
  conv_lhs => rw [split]
  rw [Measure.map_add _ _ measurable_rot, m1, m2, add_comm, ← split]

lemma int_rot (F : (Fin N → ℝ) → ℂ) (hF : Measurable F) :
    ∫ φ, F (fun v => rot (φ v)) ∂(Measure.pi fun _ => arc) = ∫ φ, F φ ∂(Measure.pi fun _ => arc) := by
  have mp := measurePreserving_pi (fun _ : Fin N => arc) (fun _ => arc) fun _ => mp_rot
  have h := integral_map (μ := Measure.pi fun _ : Fin N => arc) mp.measurable.aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [mp.map_eq] at h
  exact h.symm

/-! ## The weight without the `x`-factor -/

variable (G : SimpleGraph (Fin N)) (j a : ℕ)

def Wt (φ : Fin N → ℝ) : ℂ :=
  (∏ v, dn j a (φ v)) * ∏ e ∈ G.edgeFinset, (1 + edgeW (fun v => Xi j a (φ v)) e / j)

lemma Wt_rot (hreg : IsRegular G j) (hj : j ≠ 0) (hp2 : (a : ℝ) / j < 1 / 2) (hNa : Even (N * a))
    (φ : Fin N → ℝ) : Wt G j a (fun v => rot (φ v)) = Wt G j a φ := by
  have hp0 : (0:ℝ) ≤ a / j := by positivity
  have deg : ∀ v, G.degree v = j := by
    intro v
    simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using hreg v
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = a / j := ⟨_, rfl⟩
  rw [← hp] at hp0 hp2
  have form : ∀ ψ : Fin N → ℝ, Wt G j a ψ
      = (∏ e ∈ G.edgeFinset, edgeW (fun v => denom p (circ (ψ v))) e
          * (1 + edgeW (fun v => Xi j a (ψ v)) e / j))
        * ∏ v, ((circ (ψ v))⁻¹ ^ a / ((2 * π * theta p j a : ℝ) : ℂ)) := by
    intro ψ
    rw [prod_mul_distrib, prod_edgeW]
    simp only [deg]
    unfold Wt dn dens
    rw [← hp]
    simp only [mul_div_assoc, prod_mul_distrib]
    ring
  rw [form, form]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have k : ∀ ψ : Fin N → ℝ, edgeW (fun v => denom p (circ (ψ v))) s(u, w)
          * (1 + edgeW (fun v => Xi j a (ψ v)) s(u, w) / j)
            = ((1 - p : ℝ) : ℂ) + (p : ℂ) * (circ (ψ u) * circ (ψ w)) := by
        intro ψ
        rw [BoundedDegree.Local.edgeW_mk _ he.ne, BoundedDegree.Local.edgeW_mk _ he.ne]
        unfold Xi
        rw [← hp]
        exact key_identity hp0 (by linarith) hj (denom_ne_zero hp0 hp2 _) (denom_ne_zero hp0 hp2 _)
      rw [k, k]
      simp only [circ_rot, neg_mul_neg]
  · have e : ∀ v, (circ (rot (φ v)))⁻¹ ^ a / ((2 * π * theta p j a : ℝ) : ℂ)
        = (-1) ^ a * ((circ (φ v))⁻¹ ^ a / ((2 * π * theta p j a : ℝ) : ℂ)) := by
      intro v
      rw [circ_rot, inv_neg, neg_pow]
      ring
    simp only [e]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm a,
      hNa.neg_one_pow, one_mul]

/-! ## The shift -/

/-- `g(z) = e^{-N z²/2}`. -/
def gs (M : ℝ) (z : ℂ) : ℂ := cexp (-(M * z ^ 2 / 2))

lemma hasDerivAt_gs (M : ℝ) (z : ℂ) : HasDerivAt (gs M) (-(M * z) * gs M z) z := by
  have h : HasDerivAt (fun z : ℂ => -((M:ℂ) * z ^ 2 / 2)) (-(M * z)) z := by
    have := (((hasDerivAt_pow 2 z).const_mul (M:ℂ)).div_const 2).neg
    refine this.congr_deriv ?_
    push_cast; ring
  have := h.cexp
  unfold gs
  rwa [mul_comm] at this

lemma continuous_gs (M : ℝ) : Continuous (gs M) := by unfold gs; fun_prop

lemma shift_diff (M c : ℝ) (m h : ℂ) :
    (∫ y in (-c)..c, gs M (y - (m - h))) - ∫ y in (-c)..c, gs M (y - m)
      = ∫ s in (0:ℝ)..1, h * (gs M (c - m + s * h) - gs M (-c - m + s * h)) := by
  set D : ℝ → ℝ → ℂ := fun y s => -(M * (y - m + s * h)) * gs M (y - m + s * h) with hD
  have cD : Continuous (Function.uncurry fun y s => D y s * h) := by
    have := continuous_gs M
    simp only [hD, Function.uncurry]
    fun_prop
  have ds : ∀ y s : ℝ, HasDerivAt (fun s : ℝ => gs M (y - m + s * h)) (D y s * h) s := by
    intro y s
    have l : HasDerivAt (fun s : ℝ => (y:ℂ) - m + s * h) h s := by
      have := ((hasDerivAt_id s).ofReal_comp.mul_const h).const_add ((y:ℂ) - m)
      simpa using this
    exact (hasDerivAt_gs M _).comp s l
  have dy : ∀ y s : ℝ, HasDerivAt (fun y : ℝ => gs M (y - m + s * h)) (D y s) y := by
    intro y s
    have l : HasDerivAt (fun y : ℝ => (y:ℂ) - m + s * h) 1 y := by
      have := ((hasDerivAt_id y).ofReal_comp.sub_const m).add_const ((s:ℂ) * h)
      simpa using this
    have := (hasDerivAt_gs M _).comp y l
    rwa [mul_one] at this
  have cg : ∀ b : ℂ, Continuous fun y : ℝ => gs M (y - b) := fun b =>
    (continuous_gs M).comp (Complex.continuous_ofReal.sub continuous_const)
  have i1 : ∀ y : ℝ, (∫ s in (0:ℝ)..1, D y s * h) = gs M (y - (m - h)) - gs M (y - m) := by
    intro y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => ds y s)
      ((cD.comp (Continuous.prodMk_right y)).intervalIntegrable _ _)]
    congr 2
    · push_cast; ring
    · push_cast; ring
  have i2 : ∀ s : ℝ, (∫ y in (-c)..c, D y s * h)
      = h * (gs M (c - m + s * h) - gs M (-c - m + s * h)) := by
    intro s
    have cDs : Continuous fun y => D y s := by
      have := continuous_gs M
      simp only [hD]
      fun_prop
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => dy y s) (cDs.intervalIntegrable _ _), mul_comm]
    push_cast; ring
  rw [← intervalIntegral.integral_sub ((cg _).intervalIntegrable _ _) ((cg _).intervalIntegrable _ _)]
  simp only [← i1, ← i2]
  have ig : Integrable (Function.uncurry fun y s => D y s * h)
      ((volume.restrict (Set.uIoc (-c) c)).prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (cD.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  exact intervalIntegral_integral_swap ig

/-! ## The assembly -/

set_option maxHeartbeats 2000000 in
theorem kStep (Δ : ℕ) : KStep Δ := by
  refine ⟨1 / 2, by norm_num, fun c0 c00 c0h => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Polymers.R0 Δ := ⟨_, rfl⟩
  have R00 : 0 ≤ R := by rw [hR]; exact R0_nonneg Δ
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = P1 Δ := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; exact (P1_pos Δ).le
  obtain ⟨CT, hCT⟩ : ∃ C : ℝ, C = P + 2 * R ^ 2 := ⟨_, rfl⟩
  have CT0 : 0 ≤ CT := by rw [hCT]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 8 * R + 4 * (CT + 8) := ⟨_, rfl⟩
  have B4 : 4 ≤ B := by rw [hB]; linarith
  have B0 : 0 ≤ B := by linarith
  obtain ⟨κ, κp, N1, hbulk⟩ := bulk Δ (c := c0) (B := B) c00 B0
  obtain ⟨κ', hκ'⟩ : ∃ k : ℝ, k = min κ 1 := ⟨_, rfl⟩
  have κ'p : 0 < κ' := by rw [hκ']; exact lt_min κp one_pos
  have κ'κ : κ' ≤ κ := by rw [hκ']; exact min_le_left _ _
  have κ'1 : κ' ≤ 1 := by rw [hκ']; exact min_le_right _ _
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 2 + 2 * B + √(π / (1 / 8)) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have h5 : Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-(κ' / 2 * N)) * W) atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (κ' / 2) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := this.mul_const W
    rw [zero_mul] at h
    refine h.congr fun N => ?_
    simp only [Function.comp, Real.rpow_one, neg_mul]
  obtain ⟨N2, h2⟩ := eventually_atTop.1 (h5.eventually_le_const one_pos)
  obtain ⟨N3, h3⟩ := bN_large (max (4 * Δ + 1) (48 * (Δ:ℝ) ^ 2))
  refine ⟨κ' / 2, by positivity, max N1 (max N2 N3), fun N hN j a hRa G hG hnorm => ?_⟩
  obtain ⟨hbj, hjN, ha1, haΔ, hNj, hNa⟩ := id hRa
  have hj := h3 N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN) j hbj
  rw [max_le_iff] at hj
  obtain ⟨hj4, hj48⟩ := hj
  have h4Δ : 4 * Δ + 1 ≤ j := by exact_mod_cast hj4
  have j0 : 0 < j := by omega
  have j0' : (0:ℝ) < j := by exact_mod_cast j0
  have h4a : 4 * a ≤ j := by omega
  have p2 : (a:ℝ) / j < 1 / 2 := by
    have : (4:ℝ) * a ≤ j := by exact_mod_cast h4a
    have : (1:ℝ) ≤ a := by exact_mod_cast ha1
    rw [div_lt_iff₀ j0']; linarith
  have hN0 : 0 < N := by omega
  have hN0' : (0:ℝ) < N := by exact_mod_cast hN0
  have N1' : (1:ℝ) ≤ N := by exact_mod_cast hN0
  have hreg : IsRegular G j := (mem_filter.1 hG).2
  have w0 : Fin N := ⟨0, hN0⟩
  have sa : 1 ≤ √(a:ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast ha1)
  have psi0 : psi j a ((0:ℝ):ℂ) = 1 := by
    have := mom_zero (j := j) (a := a) ha1 (by omega)
    unfold psi
    simpa [mom] using this
  have h0 : Loc0 Δ j a 0 :=
    { a1 := ha1
      aΔ := haΔ
      aj := h4a
      x1 := by norm_num
      ψ := by rw [psi0, sub_self, norm_zero]; norm_num }
  have hX : ∀ φ, ‖Xi j a φ‖ ≤ R := fun φ => by rw [hR]; exact Xi_le h0 φ
  have dle : ∀ φ, ‖dn j a φ‖ ≤ P / (2 * π) := by
    intro φ
    have e : rho j a 0 φ = dn j a φ := by
      unfold rho
      rw [psi0]
      simp
    rw [← e, hP]
    exact rho_le h0 φ
  have chl : ∀ φ, ‖chi j a φ‖ ≤ 1 := by
    intro φ
    refine (chi_le ha1 h4a φ).trans ?_
    rw [div_le_one j0']
    have : (a:ℝ) ≤ Δ := by exact_mod_cast haΔ
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
    have := sq_nonneg (Δ:ℝ)
    linarith
  have cX : Continuous (Xi j a) := continuous_xi p2
  have cd : Continuous (dn j a) := continuous_dens p2
  have cch : Continuous (chi j a) := continuous_chi p2
  -- continuity and bounds of the weight
  have cprod : Continuous fun φ : Fin N → ℝ => ∏ v, dn j a (φ v) :=
    continuous_finsetProd _ fun v _ => cd.comp (continuous_apply v)
  have cedge : Continuous fun φ : Fin N → ℝ =>
      ∏ e ∈ G.edgeFinset, (1 + edgeW (fun v => Xi j a (φ v)) e / j) := by
    refine continuous_finsetProd _ fun e _ => continuous_const.add (Continuous.div_const ?_ _)
    unfold edgeW
    refine continuous_finsetProd _ fun v _ => ?_
    split_ifs
    · exact cX.comp (continuous_apply v)
    · exact continuous_const
  have cW : Continuous (Wt G j a) := cprod.mul cedge
  set Th : (Fin N → ℝ) → ℂ := fun φ => ∑ v, Xi j a (φ v) with hTh
  set H : (Fin N → ℝ) → ℂ := fun φ => ∑ v, chi j a (φ v) with hH
  have cTh : Continuous Th := continuous_finsetSum _ fun v _ => cX.comp (continuous_apply v)
  have cH : Continuous H := continuous_finsetSum _ fun v _ => cch.comp (continuous_apply v)
  have nTh : ∀ φ, ‖Th φ‖ ≤ N * R := fun φ => by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun v _ => hX (φ v)).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have nH : ∀ φ, ‖H φ‖ ≤ N := fun φ => by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun v _ => chl (φ v)).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have cardE : G.edgeFinset.card ≤ N * j := by
    have s := G.sum_degrees_eq_twice_card_edges
    have d : ∀ v, G.degree v = j := by
      intro v
      simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using hreg v
    simp only [d, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at s
    omega
  have nW : ∀ φ, ‖Wt G j a φ‖ ≤ Real.exp (N * (P + R ^ 2)) := by
    intro φ
    have b1 : ‖∏ v, dn j a (φ v)‖ ≤ Real.exp (N * P) := by
      rw [norm_prod, Real.exp_nat_mul]
      refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => dle (φ v)).trans ?_
      rw [prod_const, card_univ, Fintype.card_fin]
      refine pow_le_pow_left₀ (div_nonneg P0 (by positivity)) ?_ _
      have h1 : P / (2 * π) ≤ P := div_le_self P0 (by have := Real.pi_gt_three; linarith)
      have h2 := Real.add_one_le_exp P
      linarith
    have b2 : ‖∏ e ∈ G.edgeFinset, (1 + edgeW (fun v => Xi j a (φ v)) e / j)‖ ≤ Real.exp (N * R ^ 2) := by
      have one : ∀ e ∈ G.edgeFinset, ‖1 + edgeW (fun v => Xi j a (φ v)) e / j‖ ≤ Real.exp (R ^ 2 / j) := by
        intro e he
        have ny : ‖edgeW (fun v => Xi j a (φ v)) e / j‖ ≤ R ^ 2 / j := by
          induction e using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
            rw [BoundedDegree.Local.edgeW_mk _ he.ne, norm_div, Complex.norm_natCast, norm_mul, sq]
            exact div_le_div_of_nonneg_right (mul_le_mul (hX _) (hX _) (norm_nonneg _) R00) j0'.le
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        have := Real.add_one_le_exp (R ^ 2 / j)
        linarith
      rw [norm_prod]
      refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) one).trans ?_
      rw [prod_const, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have c1 : (G.edgeFinset.card : ℝ) ≤ N * j := by exact_mod_cast cardE
      refine (mul_le_mul_of_nonneg_right c1 (by positivity)).trans (le_of_eq ?_)
      field_simp
    unfold Wt
    rw [norm_mul, mul_add, Real.exp_add]
    exact mul_le_mul b1 b2 (norm_nonneg _) (Real.exp_pos _).le
  -- `Wc` through `Wt`
  set f : ℝ → ℂ := fun x => (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * Wc G j a 1 x with hf
  have fint : Integrable f := (Jint_univ G (j := j) (a := a) hN0 p2).1
  set m : ℝ → (Fin N → ℝ) → ℂ := fun s φ => (Th φ - s * H φ) / N with hm
  set V : ℝ → ℝ → ℂ := fun y s =>
    ∫ φ, Wt G j a φ * gs N (y - m s φ) ∂(Measure.pi fun _ => arc) with hV
  have gsx : ∀ x : ℝ, ∀ φ : Fin N → ℝ, (Real.exp (-(N * x ^ 2 / 2)) : ℂ) * Wf G j a 1 x φ
      = Wt G j a φ * gs N (x - m 0 φ) := by
    intro x φ
    have e : gs N (x - m 0 φ) = cexp (-(N * x ^ 2 / 2)) * cexp (x * Th φ - 1 / (2 * N) * Th φ ^ 2) := by
      unfold gs
      rw [← Complex.exp_add]
      congr 1
      have : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
      simp only [hm, Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_natCast]
      field_simp
      ring
    rw [e, Complex.ofReal_exp]
    unfold Wf Wt
    simp only [hTh, Xi, dn, one_mul]
    push_cast
    ring
  have f0 : ∀ y : ℝ, f y = V y 0 := by
    intro y
    simp only [hf, hV, Wc]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun φ => gsx y φ)
  have cm : ∀ s, Continuous (m s) := fun s => (cTh.sub (continuous_const.mul cH)).div_const _
  have f1 : ∀ y : ℝ, f (-(2 * √a) - y) = V y 1 := by
    intro y
    rw [f0]
    simp only [hV]
    have meas : Measurable fun φ => Wt G j a φ * gs N ((-(2 * √a) - y : ℝ) - m 0 φ) :=
      (cW.mul ((continuous_gs _).comp (continuous_const.sub (cm 0)))).measurable
    rw [← int_rot _ meas]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp only
    rw [Wt_rot G j a hreg j0.ne' p2 hNa]
    have thr : Th (fun v => rot (φ v)) = H φ - 2 * √a * N - Th φ := by
      have : ∀ v, Xi j a (rot (φ v)) = chi j a (φ v) - 2 * √a - Xi j a (φ v) := by
        intro v
        unfold chi Xi
        rw [circ_rot]
        ring
      simp only [hTh, hH, this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have e : (((-(2 * √a) - y : ℝ)) : ℂ) - m 0 (fun v => rot (φ v)) = -((y:ℂ) - m 1 φ) := by
      have : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
      simp only [hm, thr, Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_one, one_mul]
      push_cast
      field_simp
      ring
    have g : gs N (-((y:ℂ) - m 1 φ)) = gs N ((y:ℂ) - m 1 φ) := by
      unfold gs; rw [neg_sq]
    rw [e, g]
  -- the difference of the two zones
  have nm : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ φ, ‖m s φ‖ ≤ R + 1 := by
    intro s hs φ
    simp only [hm]
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hN0']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have := mul_le_mul hs.2 (nH φ) (norm_nonneg _) zero_le_one
    have := nTh φ
    linarith
  have dzone : ‖(∫ y in (-c0)..c0, V y 1) - ∫ y in (-c0)..c0, V y 0‖ ≤ 2 * Real.exp (-(κ * N)) := by
    have c0le : -c0 ≤ c0 := by linarith
    have iy : ∀ s : ℝ, Integrable (Function.uncurry fun (y:ℝ) (φ : Fin N → ℝ) => Wt G j a φ * gs N (y - m s φ))
        ((volume.restrict (Set.uIoc (-c0) c0)).prod (Measure.pi fun _ : Fin N => arc)) := by
      intro s
      have cc : Continuous (Function.uncurry fun (y:ℝ) (φ : Fin N → ℝ) => Wt G j a φ * gs N (y - m s φ)) :=
        (cW.comp continuous_snd).mul ((continuous_gs _).comp
          ((Complex.continuous_ofReal.comp continuous_fst).sub ((cm s).comp continuous_snd)))
      have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (-c0) c0)) := by
        rw [Set.uIoc_of_le c0le]
        exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      -- the torus factor is bounded
      have box : ∀ᵐ φ ∂(Measure.pi fun _ : Fin N => arc), φ ∈ Set.univ.pi fun _ => Set.Icc 0 (2 * π) := by
        have : ∀ᵐ x ∂arc, x ∈ Set.Icc 0 (2 * π) := by
          unfold arc
          exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => Set.Ioc_subset_Icc_self hx
        have h := Filter.eventually_all.2 fun i : Fin N =>
          (MeasureTheory.Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => arc) (i := i)).eventually this
        exact h.mono fun φ hφ => Set.mem_univ_pi.2 hφ
      have K : IsCompact ((Set.Icc (-c0) c0) ×ˢ (Set.univ.pi fun _ : Fin N => Set.Icc 0 (2 * π))) :=
        isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      obtain ⟨M, hM⟩ := K.exists_bound_of_continuousOn cc.continuousOn
      refine Integrable.of_bound cc.aestronglyMeasurable M ?_
      have a1 : ∀ᵐ p ∂((volume.restrict (Set.uIoc (-c0) c0)).prod (Measure.pi fun _ : Fin N => arc)),
          p.1 ∈ Set.Icc (-c0) c0 := by
        refine Measure.quasiMeasurePreserving_fst.ae ?_
        rw [Set.uIoc_of_le c0le]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => Set.Ioc_subset_Icc_self hx
      have a2 := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.uIoc (-c0) c0))
        (ν := Measure.pi fun _ : Fin N => arc)).ae box
      filter_upwards [a1, a2] with p h1 h2
      exact hM p ⟨h1, h2⟩
    have sw : ∀ s : ℝ, (∫ y in (-c0)..c0, V y s)
        = ∫ φ, Wt G j a φ * (∫ y in (-c0)..c0, gs N (y - m s φ)) ∂(Measure.pi fun _ => arc) := by
      intro s
      simp only [hV]
      rw [intervalIntegral_integral_swap (iy s)]
      simp only [intervalIntegral.integral_const_mul]
    set h : (Fin N → ℝ) → ℂ := fun φ => H φ / N with hh
    have ms : ∀ φ, m 1 φ = m 0 φ - h φ := by
      intro φ
      simp only [hm, hh, Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_one, one_mul]
      ring
    have msh : ∀ (s : ℝ) φ, m 0 φ - (s:ℂ) * h φ = m s φ := by
      intro s φ
      simp only [hm, hh, Complex.ofReal_zero, zero_mul, sub_zero]
      ring
    have ii : ∀ s : ℝ, Integrable (fun φ => Wt G j a φ * (∫ y in (-c0)..c0, gs N (y - m s φ)))
        (Measure.pi fun _ => arc) := by
      intro s
      have i := (iy s).integral_prod_right
      rw [Set.uIoc_of_le c0le] at i
      refine i.congr (Eventually.of_forall fun φ => ?_)
      simp only [Function.uncurry]
      rw [integral_const_mul, intervalIntegral.integral_of_le c0le]
    set J : (Fin N → ℝ) → ℝ → ℂ := fun φ s => Wt G j a φ * (h φ *
      (gs N (c0 - m s φ) - gs N (-c0 - m s φ))) with hJ
    have cJ : Continuous (Function.uncurry J) := by
      have c1 : Continuous fun p : (Fin N → ℝ) × ℝ => m p.2 p.1 := by
        simp only [hm]
        exact ((cTh.comp continuous_fst).sub ((Complex.continuous_ofReal.comp continuous_snd).mul
          (cH.comp continuous_fst))).div_const _
      have ch : Continuous h := cH.div_const _
      exact (cW.comp continuous_fst).mul ((ch.comp continuous_fst).mul
        (((continuous_gs _).comp (continuous_const.sub c1)).sub
          ((continuous_gs _).comp (continuous_const.sub c1))))
    have diff : (∫ y in (-c0)..c0, V y 1) - (∫ y in (-c0)..c0, V y 0)
        = ∫ φ, (∫ s in (0:ℝ)..1, J φ s) ∂(Measure.pi fun _ => arc) := by
      rw [sw, sw, ← integral_sub (ii 1) (ii 0)]
      refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
      simp only
      rw [← mul_sub, ms, shift_diff, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have e1 : (c0:ℂ) - m 0 φ + s * h φ = c0 - m s φ := by rw [← msh s φ]; ring
      have e2 : -(c0:ℂ) - m 0 φ + s * h φ = -c0 - m s φ := by rw [← msh s φ]; ring
      simp only [hJ]
      rw [e1, e2]
    have iJ : Integrable (Function.uncurry J)
        ((Measure.pi fun _ : Fin N => arc).prod (volume.restrict (Set.uIoc (0:ℝ) 1))) := by
      have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (0:ℝ) 1)) := by
        rw [Set.uIoc_of_le zero_le_one]
        exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine Integrable.of_bound cJ.aestronglyMeasurable
        (Real.exp (N * (P + R ^ 2)) * (1 * (2 * Real.exp (N * (c0 + R + 1) ^ 2)))) ?_
      have a1 : ∀ᵐ p ∂((Measure.pi fun _ : Fin N => arc).prod (volume.restrict (Set.uIoc (0:ℝ) 1))),
          p.2 ∈ Set.Icc (0:ℝ) 1 := by
        refine Measure.quasiMeasurePreserving_snd.ae ?_
        rw [Set.uIoc_of_le zero_le_one]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => Set.Ioc_subset_Icc_self hx
      filter_upwards [a1] with p hp
      obtain ⟨φ, s⟩ := p
      simp only [Function.uncurry, hJ]
      have gb : ∀ y : ℝ, |y| ≤ c0 → ‖gs N (y - m s φ)‖ ≤ Real.exp (N * (c0 + R + 1) ^ 2) := by
        intro y hy
        unfold gs
        refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
        rw [norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
          (Nat.cast_nonneg _), show ‖(2:ℂ)‖ = 2 by norm_num]
        have h1 : ‖(y:ℂ) - m s φ‖ ≤ c0 + R + 1 := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, add_assoc]
          exact add_le_add hy (nm s hp φ)
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hN0'.le
        have h3 : 0 ≤ (N:ℝ) * ‖(y:ℂ) - m s φ‖ ^ 2 := by positivity
        linarith
      rw [norm_mul, norm_mul]
      refine mul_le_mul (nW φ) (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one) (by positivity)
        (Real.exp_pos _).le
      · simp only [hh]
        rw [norm_div, Complex.norm_natCast, div_le_one hN0']
        exact nH φ
      · rw [two_mul]
        refine (norm_sub_le _ _).trans (add_le_add (gb c0 (abs_of_pos c00).le) ?_)
        have := gb (-c0) (by rw [abs_neg, abs_of_pos c00])
        simpa only [Complex.ofReal_neg] using this
    rw [diff, ← intervalIntegral_integral_swap (f := fun s φ => J φ s) iJ.swap]
    have each : ∀ s ∈ Set.uIoc (0:ℝ) 1, ‖∫ φ, J φ s ∂(Measure.pi fun _ => arc)‖
        ≤ 2 * Real.exp (-(κ * N)) := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have s0 : 0 ≤ s := hs.1.le
      have s1 : s ≤ 1 := hs.2
      have bd : ∀ (y0 : ℝ), |y0| = c0 → ∀ w : Fin N,
          ‖∫ φ, Wt G j a φ * gs N (y0 - m s φ) * chi j a (φ w) ∂(Measure.pi fun _ => arc)‖
            ≤ Real.exp (-(κ * N)) := by
        intro y0 hy0 w
        have e : ∀ φ : Fin N → ℝ, Wt G j a φ * gs N (y0 - m s φ) * chi j a (φ w)
            = (Real.exp (-(N * y0 ^ 2 / 2)) : ℂ) * Ib G j a y0 s w (chi j a) φ := by
          intro φ
          have zsum : ∑ v, zs j a s (φ v) = Th φ - s * H φ := by
            simp only [zs, hTh, hH, sum_sub_distrib, mul_sum]
          have g : gs N (y0 - m s φ) = cexp (-(N * y0 ^ 2 / 2))
              * cexp (y0 * (∑ v, zs j a s (φ v)) - (∑ v, zs j a s (φ v)) ^ 2 / (2 * N)) := by
            unfold gs
            rw [← Complex.exp_add]
            congr 1
            have : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
            rw [zsum]
            simp only [hm, Complex.ofReal_natCast]
            field_simp
            ring
          rw [g, Complex.ofReal_exp]
          unfold Wt Ib
          push_cast
          ring
        simp only [e]
        rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have sq : y0 ^ 2 = c0 ^ 2 := by rw [← sq_abs, hy0]
        have far2 : c0 ≤ |y0 + 2 * √a| := by
          have h1 : -c0 ≤ y0 := by rw [← hy0]; exact neg_abs_le _
          refine le_trans ?_ (le_abs_self _)
          linarith
        exact hbulk N (le_trans (le_max_left _ _) hN) j a hRa G hG hnorm y0 hy0.ge far2
          (by rw [hy0]; linarith) s s0 s1 w (chi j a) cch chl
      have split : ∀ φ, J φ s = (N:ℂ)⁻¹ * ∑ w, (Wt G j a φ * gs N (c0 - m s φ) * chi j a (φ w)
          - Wt G j a φ * gs N ((-c0 : ℝ) - m s φ) * chi j a (φ w)) := by
        intro φ
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
        simp only [hJ, hh, hH, Complex.ofReal_neg]
        ring
      have ic : ∀ (y0 : ℂ) (w : Fin N), Integrable (fun φ => Wt G j a φ * gs N (y0 - m s φ)
          * chi j a (φ w)) (Measure.pi fun _ => arc) := by
        intro y0 w
        have c : Continuous fun φ => Wt G j a φ * gs N (y0 - m s φ) * chi j a (φ w) :=
          (cW.mul ((continuous_gs _).comp (continuous_const.sub (cm s)))).mul (cch.comp (continuous_apply w))
        refine Integrable.of_bound c.aestronglyMeasurable
          (Real.exp (N * (P + R ^ 2)) * Real.exp (N * (‖y0‖ + R + 1) ^ 2) * 1)
          (Eventually.of_forall fun φ => ?_)
        rw [norm_mul, norm_mul]
        refine mul_le_mul (mul_le_mul (nW φ) ?_ (norm_nonneg _) (Real.exp_pos _).le) (chl _)
          (norm_nonneg _) (by positivity)
        unfold gs
        refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
        rw [norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
          (Nat.cast_nonneg _), show ‖(2:ℂ)‖ = 2 by norm_num]
        have h1 : ‖y0 - m s φ‖ ≤ ‖y0‖ + R + 1 := by
          refine (norm_sub_le _ _).trans ?_
          rw [add_assoc]
          exact add_le_add le_rfl (nm s ⟨s0, s1⟩ φ)
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hN0'.le
        have h3 : 0 ≤ (N:ℝ) * ‖y0 - m s φ‖ ^ 2 := by positivity
        linarith
      simp only [split]
      rw [integral_const_mul, integral_finsetSum _ fun w _ => (by
        exact (ic _ w).sub (ic _ w)), norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN0']
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 2 * Real.exp (-(κ * N)))
        fun w _ => ?_).trans (le_of_eq ?_))
      · rw [integral_sub (ic _ w) (ic _ w), two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (bd c0 (abs_of_pos c00) w)
          (bd (-c0) (by rw [abs_neg, abs_of_pos c00]) w))
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const each).trans (le_of_eq ?_)
    rw [sub_zero, abs_one, mul_one]
  -- the rest of the line
  set Ic : Set ℝ := Set.Icc (-c0) c0 with hIc
  set Im : Set ℝ := Set.Icc (-(2 * √a) - c0) (-(2 * √a) + c0) with hIm
  have disj : Disjoint Ic Im := by
    rw [Set.disjoint_left]
    intro y h1 h2
    have := h1.1
    have := h2.2
    linarith
  have rest : ∀ x ∈ (Ic ∪ Im)ᶜ, ‖f x‖ ≤ (Set.Icc (-B) B).indicator (fun _ => Real.exp (-(κ * N))) x
      + Real.exp (-(N:ℝ)) * Real.exp (-(1 / 8) * x ^ 2) := by
    intro x hx
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hx
    obtain ⟨x1, x2⟩ := hx
    have far1 : c0 ≤ |x| := by
      by_contra c
      rw [not_le, abs_lt] at c
      exact x1 ⟨c.1.le, c.2.le⟩
    have far2 : c0 ≤ |x + 2 * √a| := by
      by_contra c
      rw [not_le, abs_lt] at c
      exact x2 ⟨by linarith [c.1], by linarith [c.2]⟩
    have nf : ‖f x‖ = Real.exp (-(N * x ^ 2 / 2)) * ‖Wc G j a 1 x‖ := by
      simp only [hf]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hxB : |x| ≤ B
    · have m1 : x ∈ Set.Icc (-B) B := abs_le.1 hxB
      rw [Set.indicator_of_mem m1]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      have e : Wc G j a 1 x = ∫ φ, Ib G j a x 0 w0 (fun _ => 1) φ ∂(Measure.pi fun _ => arc) := by
        unfold Wc
        refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
        unfold Wf Ib zs Xi dn
        simp only [Complex.ofReal_zero, zero_mul, sub_zero, mul_one, one_mul]
        congr 3
        ring
      rw [nf, e]
      exact hbulk N (le_trans (le_max_left _ _) hN) j a hRa G hG hnorm x far1 far2 hxB 0 le_rfl
        zero_le_one w0 (fun _ => 1) continuous_const (fun _ => by rw [norm_one])
    · have m1 : x ∉ Set.Icc (-B) B := fun c => hxB (abs_le.2 c)
      rw [Set.indicator_of_notMem m1, zero_add]
      rw [not_le] at hxB
      have nWc : ‖Wc G j a 1 x‖ ≤ Real.exp (N * (CT + R * |x|)) * (2 * π) ^ N := by
        have m2 : (Measure.pi fun _ : Fin N => arc).real Set.univ = (2 * π) ^ N := by
          have : arc.real Set.univ = 2 * π := by
            unfold arc
            rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
            ring
          rw [measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
          simp only [← measureReal_def, this, prod_const, card_univ, Fintype.card_fin]
        unfold Wc
        rw [← m2]
        refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun φ => ?_)
        have e : Wf G j a 1 x φ = Wt G j a φ * cexp (x * Th φ - 1 / (2 * N) * Th φ ^ 2) := by
          unfold Wf Wt
          simp only [hTh, Xi, dn, one_mul]
          ring
        have ex : ‖cexp (x * Th φ - 1 / (2 * N) * Th φ ^ 2)‖ ≤ Real.exp (N * (R * |x| + R ^ 2)) := by
          refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((norm_sub_le _ _).trans ?_))
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have a1 := mul_le_mul_of_nonneg_left (nTh φ) (abs_nonneg x)
          have a2 := pow_le_pow_left₀ (norm_nonneg _) (nTh φ) 2
          have a3 : ‖(1:ℂ) / (2 * N)‖ = 1 / (2 * N) := by
            rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, show ‖(2:ℂ)‖ = 2 by norm_num]
          have a4 : 1 / (2 * (N:ℝ)) * ‖Th φ‖ ^ 2 ≤ N * R ^ 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            have : 0 ≤ (N:ℝ) ^ 2 * R ^ 2 := by positivity
            nlinarith
          rw [a3]
          linarith
        rw [e, norm_mul]
        refine (mul_le_mul (nW φ) ex (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← Real.exp_add, hCT]; congr 1; ring
      have two : (2 * π) ^ N ≤ Real.exp (N * 6) := by
        rw [Real.exp_nat_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have := Real.add_one_le_exp (6:ℝ)
        have := Real.pi_lt_d2
        linarith
      rw [nf]
      refine (mul_le_mul_of_nonneg_left (nWc.trans (mul_le_mul_of_nonneg_left two (Real.exp_pos _).le))
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have x8 : 8 * R ≤ |x| := by rw [hB] at hxB; linarith
      have x4 : 16 * (CT + 8) ≤ x ^ 2 := by
        have h1 : 4 * (CT + 8) ≤ |x| := by rw [hB] at hxB; linarith
        have h4 : 4 ≤ |x| := by linarith
        have := mul_le_mul h1 h4 (by norm_num) (abs_nonneg x)
        rw [← sq, sq_abs] at this
        linarith
      have h1 := mul_le_mul_of_nonneg_right x8 (abs_nonneg x)
      have h2 : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
      have key : CT + R * |x| + 7 + x ^ 2 / 8 ≤ x ^ 2 / 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left key hN0'.le
      have h4 : x ^ 2 / 8 ≤ N * (x ^ 2 / 8) := le_mul_of_one_le_left (by positivity) N1'
      nlinarith
  -- assembly
  have gi : Integrable (fun x : ℝ => (Set.Icc (-B) B).indicator (fun _ => Real.exp (-(κ * N))) x) :=
    (integrableOn_const (μ := volume) (s := Set.Icc (-B) B) (C := Real.exp (-(κ * N)))
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have gg : Integrable (fun x : ℝ => Real.exp (-(N:ℝ)) * Real.exp (-(1 / 8) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  have restb : ‖∫ x in (Ic ∪ Im)ᶜ, f x‖
      ≤ 2 * B * Real.exp (-(κ * N)) + Real.exp (-(N:ℝ)) * √(π / (1 / 8)) := by
    have mc : MeasurableSet (Ic ∪ Im)ᶜ := (measurableSet_Icc.union measurableSet_Icc).compl
    refine (norm_integral_le_of_norm_le (gi.add gg).integrableOn
      ((ae_restrict_mem mc).mono fun x hx => rest x hx)).trans ?_
    refine (setIntegral_le_integral (gi.add gg) (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
    · simp only [Pi.zero_apply, Pi.add_apply]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) (by positivity)
    · simp only [Pi.add_apply]
      rw [integral_add gi gg, integral_indicator measurableSet_Icc, setIntegral_const, integral_const_mul,
        integral_gaussian, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
  have total : ∫ x, f x = (∫ x in Ic, f x) + (∫ x in Im, f x) + ∫ x in (Ic ∪ Im)ᶜ, f x := by
    rw [← setIntegral_union disj measurableSet_Icc fint.integrableOn fint.integrableOn,
      integral_add_compl (s := Ic ∪ Im) (measurableSet_Icc.union measurableSet_Icc) fint]
  have c0le : -c0 ≤ c0 := by linarith
  have eIc : ∫ x in Ic, f x = ∫ y in (-c0)..c0, V y 0 := by
    rw [hIc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le c0le]
    simp only [f0]
  have eIm : ∫ x in Im, f x = ∫ y in (-c0)..c0, V y 1 := by
    rw [hIm, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    simp only [← f1]
    rw [intervalIntegral.integral_comp_sub_left f]
    congr 1 <;> ring
  have J1 : Jint G j a Set.univ = (√(N / (2 * π)) : ℂ) * ∫ x, f x := by
    unfold Jint
    rw [setIntegral_univ]
  have J2 : Jint G j a (Set.Icc (-c0) c0) = (√(N / (2 * π)) : ℂ) * ∫ x in Ic, f x := rfl
  have diff : Jint G j a Set.univ - 2 * Jint G j a (Set.Icc (-c0) c0)
      = (√(N / (2 * π)) : ℂ) * (((∫ x in Im, f x) - ∫ x in Ic, f x) + ∫ x in (Ic ∪ Im)ᶜ, f x) := by
    rw [J1, J2, total]; ring
  rw [diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have sN : √(N / (2 * π)) ≤ N := by
    have h1 : (N:ℝ) / (2 * π) ≤ N := div_le_self hN0'.le (by have := Real.pi_gt_three; linarith)
    rw [Real.sqrt_le_left hN0'.le]
    have : (N:ℝ) ≤ N ^ 2 := le_self_pow₀ N1' two_ne_zero
    linarith
  have e1 : Real.exp (-(κ * N)) ≤ Real.exp (-(κ' * N)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right κ'κ hN0'.le))
  have e2 : Real.exp (-(N:ℝ)) ≤ Real.exp (-(κ' * N)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_of_le_one_left hN0'.le κ'1))
  have inner : ‖((∫ x in Im, f x) - ∫ x in Ic, f x) + ∫ x in (Ic ∪ Im)ᶜ, f x‖
      ≤ W * Real.exp (-(κ' * N)) := by
    rw [eIm, eIc]
    rw [eIc] at *
    refine (norm_add_le _ _).trans ((add_le_add dzone restb).trans ?_)
    have a1 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 2 + 2 * B by linarith)
    have a2 := mul_le_mul_of_nonneg_right e2 (Real.sqrt_nonneg (π / (1 / 8)))
    rw [hW]
    linarith
  refine (mul_le_mul sN inner (norm_nonneg _) hN0'.le).trans ?_
  have fin := h2 N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have e3 : Real.exp (-(κ' * N)) = Real.exp (-(κ' / 2 * N)) * Real.exp (-(κ' / 2 * N)) := by
    rw [← Real.exp_add]; congr 1; ring
  have := mul_le_mul_of_nonneg_right fin (Real.exp_pos (-(κ' / 2 * N))).le
  rw [one_mul] at this
  refine le_trans (le_of_eq ?_) this
  rw [e3]; ring

end

end BoundedDegree.Local.Zones
