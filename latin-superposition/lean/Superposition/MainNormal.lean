module

public import Superposition.Clt
public import Schedules.Limit
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The normal law from its steps
-/

@[expose] public section

namespace Superposition

open Finset Equiv Filter Schedules MeasureTheory ProbabilityTheory
open scoped Topology NNReal

variable {n : ℕ}

/-! ## The uniform law on the pairs `(U, V)` -/

/-- Pairs of permutations. -/
abbrev Two (n : ℕ) : Type := Perm (Fin n) × Perm (Fin n)

local instance instMeas {n : ℕ} : MeasurableSpace (Two n) := ⊤
local instance instSing {n : ℕ} : MeasurableSingletonClass (Two n) := ⟨fun _ => trivial⟩

noncomputable def law (n : ℕ) : Measure (Two n) := Measure.uniformOfFinset (univ : Finset (Two n))

theorem card_two (n : ℕ) : ((univ : Finset (Two n)).card : ℝ) = (n.factorial : ℝ) ^ 2 := by
  rw [card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; push_cast; ring

theorem card_two_ne (n : ℕ) : ((univ : Finset (Two n)).card : ENNReal) ≠ 0 := by
  exact_mod_cast (Finset.card_pos.2 ⟨(1, 1), mem_univ _⟩).ne'

instance (n : ℕ) : IsProbabilityMeasure (law n) := by
  refine ⟨?_⟩
  unfold law
  rw [Measure.uniformOfFinset, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (card_two_ne n) (ENNReal.natCast_ne_top _)

theorem integral_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Two n → E) :
    ∫ x, f x ∂(law n) = ((n.factorial : ℝ) ^ 2)⁻¹ • ∑ x, f x := by
  unfold law
  rw [Measure.uniformOfFinset, integral_finsetSum_measure fun F _ =>
    (Integrable.of_finite (μ := Measure.dirac F)).smul_measure (ENNReal.inv_ne_top.2 (card_two_ne n))]
  simp only [integral_smul_measure, integral_dirac]
  rw [smul_sum, ← card_two]
  simp

/-- The normalised number of pairs. -/
noncomputable def normR (J K : Fin n → Perm (Fin n)) (x : Two n) : ℝ :=
  ((numPairs J K x.1 x.2 : ℝ) - meanR J K) / Real.sqrt (varR J K)

theorem cdf_eq (J K : Fin n → Perm (Fin n)) (t : ℝ) : (law n).real {x | normR J K x ≤ t} = cdfR J K t := by
  classical
  rw [← integral_indicator_one (μ := law n) (s := {x | normR J K x ≤ t}) trivial, integral_law]
  unfold cdfR average normR
  rw [smul_eq_mul, inv_mul_eq_div, Fintype.sum_prod_type]
  congr 1

/-! ## Characteristic functions -/

/-- The kernel mean commutes with a real linear form. -/
theorem E_clm {α : Type} [Fintype α] (K : Kern α) (L : ℂ →L[ℝ] ℝ) (m : ℕ) (f : List α → ℂ) (h : List α) :
    L (K.E m f h) = K.E m (fun h => L (f h)) h := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih => simp only [Kern.E, map_sum, map_smul, ih]

theorem mean_of_triples (φ : Two n → ℝ) (hn : 0 < n) :
    (chain n).E n (fun h => φ (hU h, ht h * (hs h)⁻¹)) [] = ((n.factorial : ℝ) ^ 2)⁻¹ * ∑ x, φ x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [E_state (fun U σ τ => φ (U, τ * σ⁻¹)) m le_rfl]
  unfold av3
  have : ∀ U : Perm (Fin (m + 1)), av2 (fun σ τ => φ (U, τ * σ⁻¹)) = av fun V => φ (U, V) := fun U =>
    av2_quot fun V => φ (U, V)
  simp only [this]
  rw [← average_eq fun U V => φ (U, V)]
  unfold average
  rw [Fintype.sum_prod_type, inv_mul_eq_div]

theorem char_eq (G : Centred) {J K : Fin n → Perm (Fin n)} (hJ : LatinSeq.IsLatinSquare J)
    (hK : LatinSeq.IsLatinSquare K) (hn : 0 < n) (u : ℝ) :
    ∫ x, Complex.exp (Complex.I * (u * normR J K x : ℝ)) ∂(law n) =
      (chain n).E n (fun h => Complex.exp (Complex.I *
        ((-u) * pathSum (xiP (par J) (par K) (Real.sqrt (varR J K))) h : ℝ))) [] := by
  set s := Real.sqrt (varR J K) with hs'
  have nr : ∀ U V, normR J K (U, V) = -(((missing (par J) (par K) U V : ℝ) - (n : ℝ) ^ 2 * dr n) / s) := by
    intro U V
    have h := numPairs_add_missing hJ hK U V
    have t : (numPairs J K U V : ℝ) + missing (par J) (par K) U V = (n : ℝ) ^ 2 := by exact_mod_cast h
    have m := theoremMean n J K hJ hK
    unfold normR
    rw [m, ← hs', show (numPairs J K U V : ℝ) = (n : ℝ) ^ 2 - missing (par J) (par K) U V by linarith]
    unfold dr
    ring
  have e : (chain n).E n (fun h => Complex.exp (Complex.I * ((-u) * pathSum (xiP (par J) (par K) s) h : ℝ))) [] =
      (chain n).E n (fun h => (fun x : Two n => Complex.exp (Complex.I * (u * normR J K x : ℝ)))
        (hU h, ht h * (hs h)⁻¹)) [] := by
    refine Kern.E_congr (K := chain n) fun h hl => ?_
    have hl' : h.length = n := by simpa using hl
    have ne : h ≠ [] := by intro q; rw [q] at hl'; simp at hl'; omega
    simp only
    rw [pathSum_xi _ _ _ h ne, hl', mart_last, nr, centre_eq G (par J) (par K)]
    congr 3; ring
  rw [e, integral_law]
  have both : ∀ L : ℂ →L[ℝ] ℝ, L (((n.factorial : ℝ) ^ 2)⁻¹ • ∑ x : Two n,
      Complex.exp (Complex.I * (u * normR J K x : ℝ))) = L ((chain n).E n (fun h => (fun x : Two n =>
        Complex.exp (Complex.I * (u * normR J K x : ℝ))) (hU h, ht h * (hs h)⁻¹)) []) := by
    intro L
    rw [E_clm, map_smul, map_sum, smul_eq_mul]
    exact (mean_of_triples (fun x => L (Complex.exp (Complex.I * (u * normR J K x : ℝ)))) hn).symm
  exact Complex.ext (both Complex.reCLM) (both Complex.imCLM)

/-! ## The limit -/

theorem var_lower : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J K : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare J →
    LatinSeq.IsLatinSquare K → (n : ℝ) ^ 2 / 20 ≤ varR J K := by
  obtain ⟨n₀, h⟩ := theoremVariance (1 / 100) (by norm_num)
  refine ⟨max n₀ 1, fun n hn J K hJ hK => ?_⟩
  have h1 := h n ((le_max_left _ _).trans hn) J K hJ hK
  have n0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
  have sig : 6 / 100 ≤ sigma2 J K := by
    unfold sigma2
    have r : ∀ L : Fin n → Perm (Fin n), 0 ≤ rho L := fun L => by unfold rho; positivity
    have a := mul_nonneg (r J) (r K)
    have p : 0 ≤ rho J * rho K / 2 * Real.exp (-2) := by positivity
    have e : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have e1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have b1 := Real.exp_one_gt_d9
    have b2 := Real.exp_one_lt_d9
    have c1 : 0.36 < Real.exp (-1) := by
      by_contra q; push Not at q
      have := mul_le_mul q b2.le (Real.exp_pos _).le (by norm_num)
      norm_num at this; linarith
    have c2 : Real.exp (-1) < 0.37 := by
      by_contra q; push Not at q
      have := mul_le_mul q b1.le (by norm_num) (Real.exp_pos _).le
      norm_num at this; linarith
    nlinarith
  have := (abs_le.1 h1).1
  have k : 1 / 20 ≤ varR J K / (n : ℝ) ^ 2 := by linarith
  rw [le_div_iff₀ (by positivity)] at k
  linarith

/-- The characteristic functions converge, for any sequence of pairs of squares. -/
theorem char_tendsto (G : Centred) (F : FourthMoment) (Q : Concentration) (W : VarConc)
    (J K : ∀ n, Fin n → Perm (Fin n)) (hJ : ∀ n, LatinSeq.IsLatinSquare (J n)) (hK : ∀ n, LatinSeq.IsLatinSquare (K n))
    (u : ℝ) : Tendsto (fun n => ∫ x, Complex.exp (Complex.I * (u * normR (J n) (K n) x : ℝ)) ∂(law n)) atTop
      (𝓝 (Complex.exp (-((u ^ 2 * 1 / 2 : ℝ) : ℂ)))) := by
  obtain ⟨n₁, V⟩ := var_lower
  set s : ℕ → ℝ := fun n => Real.sqrt (varR (J n) (K n)) with hs'
  have spos : ∀ n ≥ max n₁ 1, 0 < s n ∧ (n : ℝ) ^ 2 / 20 ≤ s n ^ 2 := by
    intro n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
    have v := V n ((le_max_left _ _).trans hn) (J n) (K n) (hJ n) (hK n)
    have v0 : 0 < varR (J n) (K n) := lt_of_lt_of_le (by positivity) v
    exact ⟨Real.sqrt_pos.2 v0, by simp only [hs']; rw [Real.sq_sqrt v0.le]; exact v⟩
  have varEq : ∀ n, av (varV (par (J n)) (par (K n))) = varR (J n) (K n) := fun n => (varR_eq (hJ n) (hK n)).symm
  have clt := martingaleCLT (fun n => Tri n) chain (fun n => n) (fun n => xiP (par (J n)) (par (K n)) (s n)) 1
    zero_le_one ?_ ?_ ?_ (-u)
  · refine (clt.congr' ?_).trans (le_of_eq ?_)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (char_eq G (hJ n) (hK n) hn u).symm
    · rw [neg_sq]
  · intro n h hl
    have hn : 0 < n := by omega
    by_cases hh : h = []
    · subst hh
      have := mean_pow_first (par (J n)) (par (K n)) hn (s n) 1
      simp only [pow_one] at this
      rw [this]
      have z : ∀ U σ τ, freeMean σ τ 0 (fun y v => incr (par (J n)) (par (K n)) U σ τ 0 y v) = 0 := fun U σ τ =>
        freeMean_incr G _ _ U σ τ hn
      simp only [z, av2_const, av_const, zero_div]
    · have := mean_pow_step (par (J n)) (par (K n)) (s n) 1 hh hl
      simp only [pow_one] at this
      rw [this]
      have z := freeMean_incr G (par (J n)) (par (K n)) (hU h) (hs h) (ht h) hl
      change freeMean (hs h) (ht h) h.length (incr (par (J n)) (par (K n)) (hU h) (hs h) (ht h) h.length) / s n = 0
      rw [z, zero_div]
  · -- conditional variances
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₂, S⟩ := sum_mean_sq G F Q W (ε / 40) (by positivity)
    refine ⟨max n₂ (max n₁ 1), fun n hn => ?_⟩
    obtain ⟨s0, sl⟩ := spos n ((le_max_right _ _).trans hn)
    have h := S n ((le_max_left _ _).trans hn) (par (J n)) (par (K n)) (par_latin (hJ n)) (par_latin (hK n)) (s n) s0
    have n0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have v0 : 0 < varR (J n) (K n) := Real.sqrt_pos.1 s0
    have one : av (varV (par (J n)) (par (K n))) / s n ^ 2 = 1 := by
      rw [varEq, Real.sq_sqrt v0.le, div_self v0.ne']
    rw [one] at h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Kern.E_nonneg (K := chain n) fun _ => abs_nonneg _)]
    refine lt_of_le_of_lt h ?_
    rw [div_lt_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left sl hε.le
    have : 0 < ε * (n : ℝ) ^ 2 := by positivity
    linarith
  · -- fourth moments
    obtain ⟨C, C0, n₂, S⟩ := sum_mean_four F
    have up : Tendsto (fun n : ℕ => 400 * C / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' ?_ ?_ up
    · filter_upwards with n
      refine Kern.E_nonneg (K := chain n) fun h => sum_nonneg fun t _ => ?_
      exact sum_nonneg fun a _ => mul_nonneg ((chain n).nonneg _ _) (by positivity)
    · filter_upwards [eventually_ge_atTop (max n₂ (max n₁ 1))] with n hn
      obtain ⟨s0, sl⟩ := spos n ((le_max_right _ _).trans hn)
      have n0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      refine (S n ((le_max_left _ _).trans hn) _ _ (par_latin (hJ n)) (par_latin (hK n)) (s n) s0).trans ?_
      have s4 : (n : ℝ) ^ 4 / 400 ≤ s n ^ 4 := by
        have := mul_le_mul sl sl (by positivity) (by positivity)
        calc (n : ℝ) ^ 4 / 400 = (n : ℝ) ^ 2 / 20 * ((n : ℝ) ^ 2 / 20) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      calc C * (n : ℝ) ^ 3 / s n ^ 4 ≤ C * (n : ℝ) ^ 3 / ((n : ℝ) ^ 4 / 400) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) s4
        _ = 400 * C / n := by field_simp

/-- The distribution functions converge, for any sequence of pairs of squares. -/
theorem cdf_tendsto (G : Centred) (F : FourthMoment) (Q : Concentration) (W : VarConc)
    (J K : ∀ n, Fin n → Perm (Fin n)) (hJ : ∀ n, LatinSeq.IsLatinSquare (J n)) (hK : ∀ n, LatinSeq.IsLatinSquare (K n))
    (x : ℝ) : Tendsto (fun n => cdfR (J n) (K n) x) atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  have hmeas : ∀ n, Measurable (normR (J n) (K n)) := fun n _ _ => trivial
  have hd : TendstoInDistribution (fun n => normR (J n) (K n)) atTop (id : ℝ → ℝ) (fun n => law n)
      (gaussianReal 0 1) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun n => (hmeas n).aemeasurable) aemeasurable_id fun t => ?_
    have h1 := char_tendsto G F Q W J K hJ hK t
    have h2 := Schedules.Limit.integral_exp_gaussian 1 t
    rw [NNReal.coe_one] at h2
    rw [← h2] at h1
    have e1 : ∀ n, charFun ((law n).map (normR (J n) (K n))) t =
        ∫ F, Complex.exp (Complex.I * (t * normR (J n) (K n) F : ℝ)) ∂(law n) := by
      intro n
      rw [charFun_apply_real, integral_map (hmeas n).aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; congr 1; push_cast; ring
    have e2 : charFun ((gaussianReal 0 1).map id) t =
        ∫ x, Complex.exp (Complex.I * (t * x : ℝ)) ∂(gaussianReal 0 1) := by
      rw [Measure.map_id, charFun_apply_real]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; congr 1; push_cast; ring
    simp only [e1, e2]
    exact h1
  have hna := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hd.tendsto (E := Set.Iic x) (by
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id, frontier_Iic]
    exact measure_singleton x)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic x))).comp h1
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply, Measure.map_apply (hmeas n) measurableSet_Iic]
  exact cdf_eq (J n) (K n) x

theorem exists_latin (n : ℕ) : ∃ J : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare J := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun x => x.elim0, fun c => c.elim0⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨fun x => Equiv.addLeft x, fun c s => ⟨s - c, ?_, fun y hy => ?_⟩⟩
    · simp
    · simp only [Equiv.coe_addLeft] at hy
      rw [← hy]; simp

/-- **The normal law from its steps.** Uniformity: a sequence of counterexamples is impossible. -/
theorem normal_of_steps (G : Centred) (F : FourthMoment) (Q : Concentration) (W : VarConc) : TheoremNormal := by
  classical
  intro t ε hε
  by_contra bad
  push Not at bad
  choose J₀ hJ₀ using exists_latin
  let P : ℕ → Prop := fun n => ∃ J K : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare J ∧ LatinSeq.IsLatinSquare K ∧
    ε < |cdfR J K t - (gaussianReal 0 1).real (Set.Iic t)|
  let J : ∀ n, Fin n → Perm (Fin n) := fun n => if h : P n then h.choose else J₀ n
  let K : ∀ n, Fin n → Perm (Fin n) := fun n => if h : P n then h.choose_spec.choose else J₀ n
  have hJ : ∀ n, LatinSeq.IsLatinSquare (J n) := fun n => by
    simp only [J]; split_ifs with h
    · exact h.choose_spec.choose_spec.1
    · exact hJ₀ n
  have hK : ∀ n, LatinSeq.IsLatinSquare (K n) := fun n => by
    simp only [K]; split_ifs with h
    · exact h.choose_spec.choose_spec.2.1
    · exact hJ₀ n
  obtain ⟨n₀, lim⟩ := Metric.tendsto_atTop.1 (cdf_tendsto G F Q W J K hJ hK t) ε hε
  obtain ⟨n, hn, J', K', h1, h2, h3⟩ := bad n₀
  have p : P n := ⟨J', K', h1, h2, h3⟩
  have l := lim n hn
  have far : ε < |cdfR (J n) (K n) t - (gaussianReal 0 1).real (Set.Iic t)| := by
    simp only [J, K, dif_pos p]
    exact p.choose_spec.choose_spec.2.2
  rw [Real.dist_eq] at l
  exact absurd l (not_lt.2 far.le)

end Superposition
