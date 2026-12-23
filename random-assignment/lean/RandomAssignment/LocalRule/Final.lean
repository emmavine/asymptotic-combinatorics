module

public import RandomAssignment.Assembly
public import RandomAssignment.Duality
public import RandomAssignment.CentreTest
public import RandomAssignment.LocalRule.Rule

/-!
# The uniform limit, given the limit for complete bipartite graphs

The local rule is that of Section 4 of the article. Its constants `α d`, `β d` depend on the
degree and are not shown to converge; instead a `d`-regular graph is compared with
`K_{d,d}`, which has the same degree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Filter

namespace RandomAssignment.LocalRule

variable {n : ℕ}

/-- The local rule, with constants depending only on the degree. -/
def LocalRuleByDegree : Prop :=
  ∀ lam η : ℝ, 0 < lam → 0 < η → ∃ Δ C : ℝ, ∃ α β : ℕ → ℝ, 0 ≤ Δ ∧ 0 ≤ C ∧
    (∀ d, 0 ≤ α d ∧ 0 ≤ β d) ∧
    ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), 0 < d → d ≤ n → IsRegular d E →
      ∃ m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ, IsRule lam Δ d E m ∧
        (∀ w, penCost lam d E w ≤ penValue lam d w (m w)) ∧
        ∫ w, penValue lam d w (m w) ∂costLaw n ≤ ∫ w, penCost lam d E w ∂costLaw n + η * n ∧
        ∑ e ∈ E, |∫ w, m w e ∂costLaw n - α d / d| ≤ C * n / d ∧
        |∫ w, ∑ e, (d : ℝ) * w e * m w e ∂costLaw n - β d * n| ≤ C * n / d

lemma cost_open_le {lam : ℝ} (hlam : 0 ≤ lam) {d : ℕ} (hd : 0 < d) (e : Fin n × Fin n) :
    (costLaw n).real {w | IsOpenC lam d (w e)} ≤ lam / d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h : MeasurePreserving (Function.eval e) (costLaw n) (expMeasure 1) :=
    measurePreserving_eval (fun _ : Fin n × Fin n => expMeasure 1) e
  have h1 : {w : Fin n × Fin n → ℝ | IsOpenC lam d (w e)}
      = Function.eval e ⁻¹' Set.Iic (lam / d) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iic, Function.eval, IsOpenC]
    rw [le_div_iff₀ hd', mul_comm]
  rw [h1, measureReal_def, h.measure_preimage measurableSet_Iic.nullMeasurableSet,
    ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq one_pos, if_pos (by positivity)]
  have := Real.add_one_le_exp (-(1 * (lam / d)))
  linarith

lemma measurableSet_coll {q R d : ℕ} (E : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (lam : ℝ) :
    MeasurableSet {a : Node q R → ℝ | Coll E e lam d a} := by
  have hR : ∀ x : Node q R, MeasurableSet {a : Node q R → ℝ | Reach lam d a x} := by
    intro x
    have : {a : Node q R → ℝ | Reach lam d a x} = ⋂ y ∈ path x, {a | IsOpenC lam d (a y)} := by
      ext a; simp [Reach]
    rw [this]
    exact Finset.measurableSet_biInter _ fun y _ => measurableSet_open _ (measurable_pi_apply y)
  have : {a : Node q R → ℝ | Coll E e lam d a} = ⋃ x, ⋃ y, ⋃ (_ : x ≠ y ∧ cur E e x = cur E e y),
      {a | Reach lam d a x} ∩ {a | Reach lam d a y} := by
    ext a
    simp only [Coll, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    refine exists_congr fun x => exists_congr fun y => ?_
    tauto
  rw [this]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun _ => (hR x).inter (hR y)

/-- The local rule exists. -/
theorem localRule_byDegree : LocalRuleByDegree := by
  intro lam η hlam hη
  -- the parameters: degree bound, smoothing, number of rounds
  set b : ℕ := ⌈4 * lam ^ 2 / η⌉₊ + 1 with hbdef
  have hb1 : 1 ≤ b := Nat.succ_pos _
  have hbr : (0:ℝ) < b := by exact_mod_cast hb1
  set ε : ℝ := min 1 (η / (4 * b)) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  set P0 : Par := ⟨lam, ε, b, 1, hlam.le, hε0, hε1, hb1, one_pos⟩ with hP0
  set C' : ℝ := (P0.Y + 1 + lam) ^ 2 * (2 * P0.L * (P0.Y + ε * b)) with hC'
  have hC'0 : 0 ≤ C' := by
    have := P0.Y_nonneg
    have := P0.L_pos
    positivity
  set κ : ℕ := ⌈C' / (η/8) ^ 2⌉₊ + 1 with hκdef
  set P : Par := ⟨lam, ε, b, κ, hlam.le, hε0, hε1, hb1, Nat.succ_pos _⟩ with hP
  have herr : err P ≤ η / 4 := by
    have hκr : (0:ℝ) < κ := by rw [hκdef]; positivity
    have h1 : C' / (η/8) ^ 2 ≤ κ := by
      rw [hκdef]; push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    have h2 : (P.Y + 1 + P.lam) * √(2 * P.L * (P.Y + P.eps * P.b) / P.κ) ≤ η / 8 := by
      change (P0.Y + 1 + lam) * √(2 * P0.L * (P0.Y + ε * b) / κ) ≤ η / 8
      have h3 : 0 ≤ P0.Y + 1 + lam := by linarith [P0.Y_nonneg, hlam.le]
      have h4 : 0 ≤ 2 * P0.L * (P0.Y + ε * b) / κ := by
        have := P0.Y_nonneg
        have := P0.L_pos
        positivity
      have h5 : ((P0.Y + 1 + lam) * √(2 * P0.L * (P0.Y + ε * b) / κ)) ^ 2 ≤ (η/8) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h4, ← mul_div_assoc, ← hC', div_le_iff₀ hκr]
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      exact (abs_le_of_sq_le_sq' h5 (by positivity)).2
    have h6 : P.eps * P.b / 2 ≤ η / 8 := by
      change ε * b / 2 ≤ η / 8
      have h7 := min_le_right 1 (η / (4 * b))
      rw [← hεdef, le_div_iff₀ (by positivity)] at h7
      linarith
    unfold err
    linarith
  have hbη : 2 * lam ^ 2 / b ≤ η / 2 := by
    have h1 : 4 * lam ^ 2 / η ≤ b := by
      rw [hbdef]; push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    rw [div_le_iff₀ hη] at h1
    rw [div_le_iff₀ hbr]
    linarith
  set R := κ + 3 with hRdef
  set C : ℝ := lam ^ 2 * Ccoll lam R * max 1 lam with hCdef
  have hCc : 0 ≤ Ccoll lam R := by unfold Ccoll; positivity
  have hC0 : 0 ≤ C := by positivity
  set α : ℕ → ℝ := fun d => d * ∫ a, mT P d a ∂treeLaw (d-1) R with hα
  set β : ℕ → ℝ := fun d => d * ∫ a, (d:ℝ) * a root0 * mT P d a ∂treeLaw (d-1) R with hβ
  have hmT0 : ∀ (q d : ℕ) (a : Node q R → ℝ), 0 ≤ mT P d a := fun q d a =>
    mbar_nonneg _ _ _ _ _
  have hapos : ∀ q : ℕ, ∀ᵐ a ∂treeLaw q R, 0 ≤ a root0 := by
    intro q
    have h : MeasurePreserving (Function.eval (root0 : Node q R)) (treeLaw q R) (expMeasure 1) :=
      measurePreserving_eval (fun _ : Node q R => expMeasure 1) _
    have h0 : ∀ᵐ x ∂expMeasure (1:ℝ), 0 ≤ x := by
      rw [ae_iff]
      simpa [not_le, Set.Iio] using expMeasure_Iio_zero
    exact h.quasiMeasurePreserving.ae h0
  refine ⟨Δbound P, C, α, β, ?_, hC0, fun d => ⟨?_, ?_⟩, fun n d E hd hdn hE => ?_⟩
  · unfold Δbound; positivity
  · exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun a => hmT0 _ _ a)
  · refine mul_nonneg (Nat.cast_nonneg _) (integral_nonneg_of_ae ?_)
    filter_upwards [hapos (d-1)] with a ha
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) (hmT0 _ _ a)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  set m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ := fun w e => mG P d E w e with hm
  have hmm : ∀ e, Measurable fun w => m w e := fun e => measurable_mG P e
  have hm01 : ∀ w e, |m w e| ≤ 1 := fun w e => by
    rw [abs_of_nonneg (mG_nonneg P w e)]; exact mG_le_one P w e
  have hrule : IsRule lam (Δbound P) d E m :=
    ⟨measurable_pi_iff.2 hmm, fun w => mG_frac P w, fun w e h => (mG_open P h).2,
      fun i w w' h => mG_stable P i w w' h⟩
  have hmint : ∀ e, Integrable (fun w => m w e) (costLaw n) := fun e =>
    integrable_of_abs_le (hmm e) 1 fun w => hm01 w e
  have hwm : ∀ e, Integrable (fun w => (d:ℝ) * w e * m w e) (costLaw n) := by
    intro e
    have := hmm e
    refine Integrable.mono' ((integrable_cost e).norm.const_mul (d:ℝ))
      (by fun_prop : Measurable fun w => (d:ℝ) * w e * m w e).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (hm01 w e)
  have hsum1 : Integrable (fun w => ∑ e, (d:ℝ) * w e * m w e) (costLaw n) :=
    integrable_finsetSum _ fun e _ => hwm e
  have hsum2 : Integrable (fun w => ∑ e, m w e) (costLaw n) :=
    integrable_finsetSum _ fun e _ => hmint e
  have hV : Integrable (fun w => penValue lam d w (m w)) (costLaw n) :=
    hsum1.add (((integrable_const _).sub hsum2).const_mul lam)
  refine ⟨m, hrule, fun w => penCost_le_frac lam d E w (m w) (hrule.matching w), ?_, ?_⟩
  · -- near-optimality
    have hcard : ∀ v : V n, ∀ w : Fin n × Fin n → ℝ, ((OG lam d E w v).card : ℝ)
        = ∑ u ∈ nbrs E v, {w | IsOpenC lam d (w (edgeOf v u))}.indicator 1 w := by
      intro v w
      unfold OG
      rw [card_filter, Nat.cast_sum]
      exact sum_congr rfl fun u _ => by simp [Set.indicator_apply]
    have hind : ∀ v u : V n, Integrable ({w : Fin n × Fin n → ℝ |
        IsOpenC lam d (w (edgeOf v u))}.indicator (1 : (Fin n × Fin n → ℝ) → ℝ)) (costLaw n) :=
      fun v u => (integrable_const 1).indicator
        (measurableSet_open _ (measurable_pi_apply _))
    have hcint : ∀ v : V n, Integrable (fun w => ((OG lam d E w v).card : ℝ)) (costLaw n) := by
      intro v
      simp_rw [hcard v]
      exact integrable_finsetSum _ fun u _ => hind v u
    have hEc : ∀ v : V n, ∫ w, ((OG lam d E w v).card : ℝ) ∂costLaw n ≤ lam := by
      intro v
      simp_rw [hcard v]
      rw [integral_finsetSum _ fun u _ => hind v u]
      have h1 : ∀ u ∈ nbrs E v, ∫ w, {w | IsOpenC lam d (w (edgeOf v u))}.indicator
          (1 : (Fin n × Fin n → ℝ) → ℝ) w ∂costLaw n ≤ lam / d := by
        intro u _
        rw [integral_indicator_one (measurableSet_open _ (measurable_pi_apply _))]
        exact cost_open_le hlam.le hd _
      refine (sum_le_sum h1).trans_eq ?_
      rw [sum_const, card_nbrs hE, nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne']
    have hXint : Integrable (badX lam d b E) (costLaw n) := by
      unfold badX
      exact integrable_finsetSum _ fun v _ => (hcint v).div_const _
    have hEX : ∫ w, badX lam d b E w ∂costLaw n ≤ 2 * n * lam / b := by
      unfold badX
      rw [integral_finsetSum _ fun v _ => (hcint v).div_const _]
      have h1 : ∀ v : V n, ∫ w, ((OG lam d E w v).card : ℝ) / b ∂costLaw n ≤ lam / b := by
        intro v
        rw [integral_div]
        exact div_le_div_of_nonneg_right (hEc v) hbr.le
      refine (sum_le_sum fun v _ => h1 v).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hpt : ∀ᵐ w ∂costLaw n, penValue lam d w (m w)
        ≤ penCost lam d E w + lam * badX lam d b E w + 2 * n * err P := by
      filter_upwards [ae_nonneg_cost n] with w hw
      exact value_le P hw
    have hCint := integrable_penCost (n := n) hlam.le d E
    have hrhs : Integrable (fun w => penCost lam d E w + lam * badX lam d b E w + 2 * n * err P)
        (costLaw n) := (hCint.add (hXint.const_mul _)).add (integrable_const _)
    refine (integral_mono_ae hV hrhs hpt).trans ?_
    have h2 : Integrable (fun w => penCost lam d E w + lam * badX lam d b E w) (costLaw n) :=
      hCint.add (hXint.const_mul _)
    rw [integral_add h2 (integrable_const _), integral_add hCint (hXint.const_mul _),
      integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have h3 := mul_le_mul_of_nonneg_left hEX hlam.le
    have h4 : lam * (2 * n * lam / b) = (2 * lam ^ 2 / b) * n := by ring
    have h5 := mul_le_mul_of_nonneg_right hbη hn0
    have h6 := mul_le_mul_of_nonneg_left herr (show (0:ℝ) ≤ 2 * n by positivity)
    linarith
  -- marginals, by the coupling with the tree
  have hcpl : ∀ e ∈ E,
      |∫ w, m w e ∂costLaw n - α d / d| ≤ (lam / d) ^ 2 * Ccoll lam R ∧
      |∫ w, (d:ℝ) * w e * m w e ∂costLaw n - β d / d|
        ≤ lam * ((lam / d) ^ 2 * Ccoll lam R) := by
    intro e he
    set q := d - 1 with hq
    set T := treeLaw q R with hT
    set ρ := (costLaw n).prod T with hρ
    have hmp : MeasurePreserving (readT (q := q) (R := R) E e lam d) ρ T :=
      measurePreserving_readT e lam
    set Cl : Set (Node q R → ℝ) := {a | Coll E e lam d a} with hCl
    have hClm : MeasurableSet Cl := measurableSet_coll E e lam
    have hcoll : T.real Cl ≤ (lam / d) ^ 2 * Ccoll lam R := coll_prob (q := q) (R := R) e hd hE he hq hlam.le
    have hmTm : Measurable fun a : Node q R → ℝ => mT P d a := measurable_mT P
    have hind : Integrable (fun x => Cl.indicator (1 : (Node q R → ℝ) → ℝ)
        (readT E e lam d x)) ρ :=
      (integrable_const (1:ℝ)).indicator (hClm.preimage hmp.measurable)
    have hindint : ∫ x, Cl.indicator (1 : (Node q R → ℝ) → ℝ) (readT E e lam d x) ∂ρ
        = T.real Cl := by
      rw [← integral_indicator_one hClm, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
      exact (measurable_const.indicator hClm).aestronglyMeasurable
    have htree : ∀ f : (Node q R → ℝ) → ℝ, Measurable f →
        ∫ a, f a ∂T = ∫ x, f (readT E e lam d x) ∂ρ := by
      intro f hf
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
    have hfst : ∀ f : (Fin n × Fin n → ℝ) → ℝ, ∫ w, f w ∂costLaw n = ∫ x, f x.1 ∂ρ := by
      intro f
      rw [hρ, integral_fun_fst, probReal_univ, one_smul]
    have habs : ∀ x : (Fin n × Fin n → ℝ) × (Node q R → ℝ),
        |m x.1 e - mT P d (readT E e lam d x)|
          ≤ Cl.indicator 1 (readT E e lam d x) := by
      intro x
      exact abs_mG_sub_mT P e hd hE he hq le_rfl (w := x.1) (z := x.2)
    have hmTint : Integrable (fun x => mT P d (readT E e lam d x)) ρ :=
      integrable_of_abs_le (hmTm.comp hmp.measurable) 1 fun x => by
        rw [abs_of_nonneg (hmT0 _ _ _)]; exact mbar_le_one _ _ _ _ _
    constructor
    · have h1 : α d / d = ∫ a, mT P d a ∂T := by
        simp only [hα]
        rw [mul_div_cancel_left₀ _ hd'.ne']
      have h2 : Integrable (fun x : (Fin n × Fin n → ℝ) × (Node q R → ℝ) => m x.1 e) ρ :=
        (hmint e).comp_fst T
      rw [h1, hfst fun w => m w e, htree _ hmTm, ← integral_sub h2 hmTint]
      refine (abs_integral_le_integral_abs.trans (integral_mono (h2.sub hmTint).abs hind
        habs)).trans ?_
      rw [hindint]; exact hcoll
    · have h1 : β d / d = ∫ a, (d:ℝ) * a root0 * mT P d a ∂T := by
        simp only [hβ]
        rw [mul_div_cancel_left₀ _ hd'.ne']
      have hfm : Measurable fun a : Node q R → ℝ => (d:ℝ) * a root0 * mT P d a :=
        ((measurable_pi_apply _).const_mul _).mul hmTm
      have h2 : Integrable (fun x : (Fin n × Fin n → ℝ) × (Node q R → ℝ) =>
          (d:ℝ) * x.1 e * m x.1 e) ρ := (hwm e).comp_fst T
      have h3 : ∀ x : (Fin n × Fin n → ℝ) × (Node q R → ℝ),
          (d:ℝ) * readT E e lam d x root0 * mT P d (readT E e lam d x)
            = d * x.1 e * mT P d (readT E e lam d x) := by
        intro x
        rw [show readT E e lam d x root0 = x.1 e from readT_root e lam x.1 x.2]
      have h4 : Integrable (fun x => (d:ℝ) * x.1 e * mT P d (readT E e lam d x)) ρ := by
        have hx : Measurable fun x : (Fin n × Fin n → ℝ) × (Node q R → ℝ) =>
            (d:ℝ) * x.1 e * mT P d (readT E e lam d x) :=
          (((measurable_pi_apply e).comp measurable_fst).const_mul _).mul
            (hmTm.comp hmp.measurable)
        have hg : Integrable (fun x : (Fin n × Fin n → ℝ) × (Node q R → ℝ) =>
            (d:ℝ) * ‖x.1 e‖) ρ := ((integrable_cost e).norm.const_mul (d:ℝ)).comp_fst T
        refine Integrable.mono' hg hx.aestronglyMeasurable (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, Real.norm_eq_abs,
          abs_of_nonneg (hmT0 _ _ _)]
        exact mul_le_of_le_one_right (by positivity) (mbar_le_one _ _ _ _ _)
      have hpos : ∀ᵐ x ∂ρ, ∀ e', 0 ≤ x.1 e' :=
        (Measure.quasiMeasurePreserving_fst (μ := costLaw n) (ν := T)).ae (ae_nonneg_cost n)
      rw [h1, hfst fun w => (d:ℝ) * w e * m w e, htree _ hfm,
        integral_congr_ae (ae_of_all ρ h3), ← integral_sub h2 h4]
      have h5 : ∀ᵐ x ∂ρ, |(d:ℝ) * x.1 e * m x.1 e - d * x.1 e * mT P d (readT E e lam d x)|
          ≤ lam * Cl.indicator 1 (readT E e lam d x) := by
        filter_upwards [hpos] with x hx
        have hdw : 0 ≤ (d:ℝ) * x.1 e := mul_nonneg hd'.le (hx e)
        have hi : 0 ≤ Cl.indicator (1 : (Node q R → ℝ) → ℝ) (readT E e lam d x) :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        rw [← mul_sub, abs_mul, abs_of_nonneg hdw]
        by_cases ho : IsOpenC lam d (x.1 e)
        · exact mul_le_mul ho (habs x) (abs_nonneg _) hlam.le
        have h6 : m x.1 e = 0 := by
          by_contra h
          exact ho (mG_open P h).2
        have h7 : mT P d (readT E e lam d x) = 0 := by
          refine mbar_of_not_mem _ _ _ fun h => ho ?_
          have h8 := (mem_OT.1 (retN_subset _ _ _ _ h)).2
          have : costNode (root0 : Node q R) root1 = root0 := by
            have h1 : ¬ IsChild (root1 : Node q R) root0 := by
              rintro ⟨_, c, h⟩; exact List.cons_ne_nil _ _ h.symm
            have h2 : ¬ IsChild (root0 : Node q R) root1 := by
              rintro ⟨_, c, h⟩; exact List.cons_ne_nil _ _ h.symm
            unfold costNode
            rw [if_neg h1, if_neg h2]
          rw [this, show readT E e lam d x root0 = x.1 e from readT_root e lam x.1 x.2] at h8
          exact h8
        rw [h6, h7, sub_self, abs_zero, mul_zero]
        exact mul_nonneg hlam.le hi
      refine (abs_integral_le_integral_abs.trans (integral_mono_ae (h2.sub h4).abs
        (hind.const_mul lam) h5)).trans ?_
      rw [integral_const_mul, hindint]
      exact mul_le_mul_of_nonneg_left hcoll hlam.le
  have hcardE : (E.card : ℝ) = n * d := card_edges hE
  have htot : ∀ c : ℝ, c ≤ max 1 lam → ∑ _e ∈ E, c * ((lam / d) ^ 2 * Ccoll lam R)
      ≤ (lam ^ 2 * Ccoll lam R * c) * n / d := by
    intro c _
    refine le_of_eq ?_
    rw [sum_const, nsmul_eq_mul, hcardE]
    field_simp
  constructor
  · refine (sum_le_sum fun e he => (hcpl e he).1).trans ?_
    have h1 := htot 1 (le_max_left _ _)
    simp only [one_mul, mul_one] at h1
    refine h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hn0) hd'.le)
    rw [hCdef]
    exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  · have h1 : ∫ w, ∑ e, (d : ℝ) * w e * m w e ∂costLaw n
        = ∑ e ∈ E, ∫ w, (d : ℝ) * w e * m w e ∂costLaw n := by
      rw [integral_finsetSum _ fun e _ => hwm e]
      refine (sum_subset (subset_univ E) fun e _ he => ?_).symm
      have : ∀ w, m w e = 0 := fun w => (hrule.matching w).support e he
      simp [this]
    have h2 : β d * n = ∑ _e ∈ E, β d / d := by
      rw [sum_const, nsmul_eq_mul, hcardE]
      field_simp
    rw [h1, h2, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e he => (hcpl e he).2).trans ?_)
    refine (htot lam (le_max_right _ _)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hn0) hd'.le)
    rw [hCdef]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-! ## Assembly -/

set_option maxHeartbeats 1000000 in
/-- For every large penalty: `E C_λ / n` is nearly the same for all `d`-regular graphs, and
`d C / n` is below it up to a small error. -/
lemma upper_and_compare (hlocal : LocalRuleByDegree) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
    ∃ lam c : ℝ, ∃ d₀ : ℕ, 0 < lam ∧ 0 < c ∧
      ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n → IsRegular d E →
        (costLaw n).real {w | (∫ y, penCost lam d E y ∂costLaw n) / n + 6 * u
            < (d:ℝ) * minCost E w / n} ≤ Real.exp (-c * n) ∧
        |(∫ y, penCost lam d E y ∂costLaw n) / n
          - (∫ y, penCost lam d (univ : Finset (Fin d × Fin d)) y ∂costLaw d) / d| ≤ 3 * u := by
  have hdual := duality
  have hcen := centres
  have htests := centreTest
  obtain ⟨M1, hM1⟩ := moments_of_duality duality 1
  obtain ⟨B, hB, hpr⟩ := prices
  obtain ⟨H, c₁, d₁, hH, hc₁, hpr⟩ := hpr u hu
  set A := 16 * B with hAdef
  set J0 : ℕ := ⌈64 * A / u⌉₊ + 1 with hJ0def
  have hJ0 : 0 < J0 := Nat.succ_pos _
  have hAJ : 64 * A ≤ u * J0 := by
    have h1 : 64 * A / u ≤ J0 := by
      rw [hJ0def]; push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    rw [div_le_iff₀ hu] at h1
    linarith
  set Ks : ℝ := 2 ^ J0 * H with hKs
  have hKs0 : 0 < Ks := by positivity
  set lam := max (2 * Ks) (4 * Ks * (max M1 0 + 3) / u) with hlamdef
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlamK : 2 * Ks ≤ lam := le_max_left _ _
  have hlamγ : 4 * Ks * (max M1 0 + 3) / u ≤ lam := le_max_right _ _
  obtain ⟨Δ, C, αf, βf, hΔ, hC, hαβ, hrule⟩ := hlocal lam u hlam hu
  have htj : ∀ j : ℕ, ∃ κ ξ c : ℝ, ∃ d₀ : ℕ, 0 < κ ∧ 0 < ξ ∧ 0 < c ∧
      ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n → IsRegular d E →
      ∀ m : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ, IsRule lam Δ d E m →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∑ e ∈ E, |∫ w, m w e ∂costLaw n - α / d| ≤ ξ * n →
      ∀ cen : V n → V n, ((Finset.univ.image cen).card : ℝ) ≤ κ * n →
        (costLaw n).real {w | ∃ f : V n → ℝ, u * n <
          |∑ e ∈ E, (m w e - α / d) * clip (4 * (2 ^ j * H)) (grad (f ∘ cen) e)|}
          ≤ Real.exp (-c * n) := fun j =>
    htests Δ lam (4 * (2 ^ j * H)) u hΔ hlam (by positivity) hu
  choose κj ξj cj dj hκj hξj hcj htj using htj
  have hR : (range J0).Nonempty := ⟨0, mem_range.2 hJ0⟩
  set κ := (range J0).inf' hR κj with hκdef
  set ξ := (range J0).inf' hR ξj with hξdef
  set c₂ := (range J0).inf' hR cj with hc₂def
  set d₂ := (range J0).sup dj with hd₂def
  have hκ : 0 < κ := (Finset.lt_inf'_iff _).2 fun j _ => hκj j
  have hξ : 0 < ξ := (Finset.lt_inf'_iff _).2 fun j _ => hξj j
  have hc₂ : 0 < c₂ := (Finset.lt_inf'_iff _).2 fun j _ => hcj j
  set c₃ := 2 * u ^ 2 / (lam * (Δ + 1)) ^ 2 with hc₃def
  have hc₃ : 0 < c₃ := by positivity
  set c₀ := min (min c₁ c₂) c₃ with hc₀def
  have hc₀ : 0 < c₀ := lt_min (lt_min hc₁ hc₂) hc₃
  set D : ℝ := 2 * C / ξ + 2 * (1 + lam) * C / u + (1 + lam) * C with hDdef
  set d₃ := ⌈D⌉₊
  set d₅ := ⌈(40 / κ) ^ 2⌉₊
  set d₆ := ⌈2 * Real.log (2 * (J0:ℝ) + 2) / c₀⌉₊
  refine ⟨lam, c₀ / 2, d₁ + d₂ + d₃ + d₅ + d₆ + 1, hlam, by positivity,
    fun n d E hd hdn hE => ?_⟩
  have hd0 : 0 < d := by omega
  have hn : 0 < n := hd0.trans_le hdn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hdr : (0:ℝ) < d := by exact_mod_cast hd0
  have hDd : D ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast (show d₃ ≤ d by omega))
  have hq1 : 0 ≤ 2 * C / ξ := by positivity
  have hq2 : 0 ≤ 2 * (1 + lam) * C / u := by positivity
  have hq3 : 0 ≤ (1 + lam) * C := by positivity
  have hsm1 : 2 * C / d ≤ ξ := by
    have h1 : 2 * C / ξ ≤ d := by linarith
    rw [div_le_iff₀ hξ] at h1
    rw [div_le_iff₀ hdr]; linarith
  have hsm2 : 2 * ((1 + lam) * C / d) ≤ u := by
    have h1 : 2 * (1 + lam) * C / u ≤ d := by linarith
    rw [div_le_iff₀ hu] at h1
    rw [← mul_div_assoc, div_le_iff₀ hdr]; linarith
  have hsm3 : (1 + lam) * C / d ≤ 1 := by
    rw [div_le_one hdr]; linarith
  -- the value of the rule on any `d`-regular graph
  have hval : ∀ (n' : ℕ) (E' : Finset (Fin n' × Fin n')), d ≤ n' → IsRegular d E' →
      |(∫ w, penCost lam d E' w ∂costLaw n') / n' - (βf d + lam * (1 - αf d))|
        ≤ u + (1 + lam) * C / d ∧
      βf d + lam * (1 - αf d) - (1 + lam) * C / d - u
        ≤ (∫ w, penCost lam d E' w ∂costLaw n') / n' := by
    intro n' E' hdn' hE'
    have hn' : 0 < n' := hd0.trans_le hdn'
    have hnr' : (0:ℝ) < n' := by exact_mod_cast hn'
    obtain ⟨m, hm, hle, hup, hmean, hcost⟩ := hrule n' d E' hd0 hdn' hE'
    have hmeas : ∀ e, Measurable fun w => m w e := fun e =>
      (measurable_pi_apply e).comp hm.measurable
    have hm1 : ∀ w e, |m w e| ≤ 1 := fun w e => by
      rw [abs_of_nonneg ((hm.matching w).nonneg e)]
      exact frac_le_one (hm.matching w) e
    have hmint : ∀ e, Integrable (fun w => m w e) (costLaw n') := fun e =>
      integrable_of_abs_le (hmeas e) 1 fun w => hm1 w e
    have hwm : ∀ e, Integrable (fun w => (d:ℝ) * w e * m w e) (costLaw n') := by
      intro e
      have := hmeas e
      refine Integrable.mono' ((integrable_cost e).norm.const_mul (d:ℝ))
        (by fun_prop : Measurable fun w => (d:ℝ) * w e * m w e).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) (hm1 w e)
    have hsum1 : Integrable (fun w => ∑ e, (d:ℝ) * w e * m w e) (costLaw n') :=
      integrable_finsetSum _ fun e _ => hwm e
    have hsum2 : Integrable (fun w => ∑ e, m w e) (costLaw n') :=
      integrable_finsetSum _ fun e _ => hmint e
    have hV : Integrable (fun w => penValue lam d w (m w)) (costLaw n') :=
      hsum1.add (((integrable_const _).sub hsum2).const_mul lam)
    have hEV : ∫ w, penValue lam d w (m w) ∂costLaw n'
        = (∫ w, ∑ e, (d:ℝ) * w e * m w e ∂costLaw n')
          + lam * (n' - ∑ e, ∫ w, m w e ∂costLaw n') := by
      unfold penValue
      have h2 : Integrable (fun w => lam * ((n':ℝ) - ∑ e, m w e)) (costLaw n') :=
        ((integrable_const _).sub hsum2).const_mul lam
      have h3 : ∫ w, ((n':ℝ) - ∑ e, m w e) ∂costLaw n' = n' - ∑ e, ∫ w, m w e ∂costLaw n' := by
        rw [integral_sub (integrable_const _) hsum2, integral_finsetSum _ fun e _ => hmint e]
        simp
      rw [integral_add hsum1 h2, integral_const_mul, h3]
    have hsupp : ∑ e, ∫ w, m w e ∂costLaw n' = ∑ e ∈ E', ∫ w, m w e ∂costLaw n' := by
      refine (sum_subset (subset_univ E') fun e _ he => ?_).symm
      have : ∀ w, m w e = 0 := fun w => (hm.matching w).support e he
      simp [this]
    have hα : |∑ e, ∫ w, m w e ∂costLaw n' - αf d * n'| ≤ C * n' / d := by
      have : αf d * n' = ∑ e ∈ E', αf d / d := by
        rw [sum_const, nsmul_eq_mul, card_edges hE']
        field_simp
      rw [hsupp, this, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans hmean
    have hCV : ∫ w, penCost lam d E' w ∂costLaw n' ≤ ∫ w, penValue lam d w (m w) ∂costLaw n' :=
      integral_mono (integrable_penCost hlam.le d E') hV hle
    have hα' := abs_le.1 hα
    have hcost' := abs_le.1 hcost
    have h1 := mul_le_mul_of_nonneg_left hα'.1 hlam.le
    have h2 := mul_le_mul_of_nonneg_left hα'.2 hlam.le
    have hξeq : C * n' / d + lam * (C * n' / d) = ((1 + lam) * C / d) * n' := by ring
    have h0 : 0 ≤ (1 + lam) * C / d := by positivity
    have hlo : (βf d + lam * (1 - αf d) - (1 + lam) * C / d - u) * n'
        ≤ ∫ w, penCost lam d E' w ∂costLaw n' := by
      linarith [hcost'.1]
    have hhi : ∫ w, penCost lam d E' w ∂costLaw n'
        ≤ (βf d + lam * (1 - αf d) + (1 + lam) * C / d + u) * n' := by
      have := mul_nonneg hu.le hnr'.le
      linarith [hcost'.2]
    have hlo' := (le_div_iff₀ hnr').2 hlo
    have hhi' := (div_le_iff₀ hnr').2 hhi
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, hlo'⟩
  obtain ⟨m, hm, hle, hup, hmean, _⟩ := hrule n d E hd0 hdn hE
  set α : ℝ := min (αf d) 1 with hαdef
  have hα0 : 0 ≤ α := le_min (hαβ d).1 zero_le_one
  have hα1 : α ≤ 1 := min_le_right _ _
  -- `α` is close to `αf d`
  have hsize : ∑ e ∈ E, ∫ w, m w e ∂costLaw n ≤ n := by
    have hmint : ∀ e, Integrable (fun w => m w e) (costLaw n) := fun e =>
      integrable_of_abs_le ((measurable_pi_apply e).comp hm.measurable) 1 fun w => by
        rw [abs_of_nonneg ((hm.matching w).nonneg e)]
        exact frac_le_one (hm.matching w) e
    rw [← integral_finsetSum _ fun e _ => hmint e]
    have h1 : ∀ w, ∑ e ∈ E, m w e ≤ n := by
      intro w
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ E)
        fun e _ _ => (hm.matching w).nonneg e).trans ?_
      rw [Fintype.sum_prod_type]
      exact (sum_le_sum fun i _ => (hm.matching w).row i).trans (by simp)
    refine (integral_mono (integrable_finsetSum _ fun e _ => hmint e) (integrable_const (n:ℝ))
      h1).trans_eq ?_
    simp
  have hαd : αf d - α ≤ C / d := by
    have h1 : ∑ e ∈ E, αf d / d - ∑ e ∈ E, ∫ w, m w e ∂costLaw n ≤ C * n / d := by
      rw [← sum_sub_distrib]
      refine le_trans (sum_le_sum fun e _ => ?_) hmean
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 : ∑ _e ∈ E, αf d / d = αf d * n := by
      rw [sum_const, nsmul_eq_mul, card_edges hE]; field_simp
    have h3 : (αf d - 1) * n ≤ (C / d) * n := by
      have : C * n / d = (C / d) * n := by ring
      linarith
    have h4 := le_of_mul_le_mul_right h3 hnr
    rw [hαdef]
    rcases le_total (αf d) 1 with h | h
    · rw [min_eq_left h, sub_self]; positivity
    · rw [min_eq_right h]; exact h4
  have hmean' : ∑ e ∈ E, |∫ w, m w e ∂costLaw n - α / d| ≤ 2 * C * n / d := by
    have h1 : ∀ e ∈ E, |∫ w, m w e ∂costLaw n - α / d|
        ≤ |∫ w, m w e ∂costLaw n - αf d / d| + C / d / d := by
      intro e _
      have h2 : |αf d / d - α / d| ≤ C / d / d := by
        rw [← sub_div, abs_div, abs_of_pos hdr,
          abs_of_nonneg (show 0 ≤ αf d - α from sub_nonneg.2 (min_le_left _ _))]
        exact div_le_div_of_nonneg_right hαd hdr.le
      exact (abs_sub_le _ (αf d / d) _).trans (add_le_add le_rfl h2)
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_edges hE]
    have h3 : (n:ℝ) * d * (C / d / d) = C * n / d := by field_simp
    have h4 : 2 * C * n / d = C * n / d + C * n / d := by ring
    linarith
  have hmeanξ : ∑ e ∈ E, |∫ w, m w e ∂costLaw n - α / d| ≤ ξ * n := by
    refine hmean'.trans ?_
    have : 2 * C * n / d = (2 * C / d) * n := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hsm1 hnr.le
  have hαu : 4 * Ks * (1 - α) ≤ u := by
    have h1 : lam * (1 - α) ≤ max M1 0 + 3 := by
      have hC1 : (∫ w, penCost lam d E w ∂costLaw n) / n ≤ M1 := by
        have h2 := hM1 n d E hd0 hdn hE
        simp only [pow_one] at h2
        refine le_trans ?_ h2
        rw [integral_div]
        refine div_le_div_of_nonneg_right ?_ hnr.le
        exact integral_mono (integrable_penCost hlam.le d E)
          ((integrable_minCost E).const_mul _) fun w => penCost_le_minCost hd0 hE lam w
      have h3 := (hval n E hdn hE).2
      have h4 := (hαβ d).2
      have h5 := le_max_left M1 0
      rcases le_total (αf d) 1 with h | h
      · rw [hαdef, min_eq_left h]; linarith
      · rw [hαdef, min_eq_right h, sub_self, mul_zero]
        have := le_max_right M1 0; linarith
    have h2 : 4 * Ks * (max M1 0 + 3) ≤ lam * u := (div_le_iff₀ hu).1 hlamγ
    have h3 : lam * (4 * Ks * (1 - α)) ≤ lam * u := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * Ks by positivity)
      linarith
    exact le_of_mul_le_mul_left h3 hlam
  obtain ⟨N, p, cen, hp0, hp1, hpim, hpsum⟩ := hcen n d E hd0 hE
  refine ⟨?_, ?_⟩
  swap
  · have h1 := abs_le.1 (hval n E hdn hE).1
    have h2 := abs_le.1 (hval d univ le_rfl isRegular_univ).1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the bad events
  set P1 := {w : Fin n × Fin n → ℝ | ∃ h : V n → ℝ, (∀ e ∈ E, grad h e ≤ d * w e) ∧ 0 ≤ Jd h ∧
    (B * n < esum d E (fun e => |grad h e|) ∨
      u * n < esum d E (fun e => max (grad h e - H) 0))}
  set bad : Fin N → ℕ → Set (Fin n × Fin n → ℝ) := fun t j => {w | ∃ f : V n → ℝ, u * n <
    |∑ e ∈ E, (m w e - α / d) * clip (4 * (2 ^ j * H)) (grad (f ∘ cen t) e)|}
  set good : Finset (Fin N) := {t | ((Finset.univ.image (cen t)).card : ℝ) ≤ κ * n} with hgooddef
  set Φ : (Fin n × Fin n → ℝ) → ℝ := fun w =>
    ∑ t ∈ good, p t * ∑ j ∈ range J0, (toMeasurable (costLaw n) (bad t j)).indicator 1 w
    with hΦdef
  set Z := {w : Fin n × Fin n → ℝ | ¬ ∀ e, 0 ≤ w e}
  set P2 := {w | 1 / 2 ≤ Φ w}
  set P3 := {w | u * n ≤ valClamp lam d m w - ∫ y, valClamp lam d m y ∂costLaw n}
  have hsub : {w | (∫ y, penCost lam d E y ∂costLaw n) / n + 6 * u
      < (d:ℝ) * minCost E w / n} ⊆ Z ∪ P1 ∪ P2 ∪ P3 ∪ ∅ := by
    intro w hw
    by_contra hout
    simp only [Set.mem_union, not_or] at hout
    obtain ⟨⟨⟨⟨hZ, h1⟩, h2⟩, h3⟩, _⟩ := hout
    have hwn : ∀ e, 0 ≤ w e := not_not.1 hZ
    have hC0 : 0 ≤ (d:ℝ) * minCost E w :=
      mul_nonneg (Nat.cast_nonneg d) (minCost_nonneg E hwn)
    obtain ⟨h, hfeas, hJ⟩ := hdual n d E w hd0 hE
    have hnorm : esum d E (fun e => |grad h e|) ≤ B * n := by
      by_contra hc
      exact h1 ⟨h, hfeas, hJ ▸ hC0, Or.inl (not_le.1 hc)⟩
    have htail : esum d E (fun e => max (grad h e - H) 0) ≤ u * n := by
      by_contra hc
      exact h1 ⟨h, hfeas, hJ ▸ hC0, Or.inr (not_le.1 hc)⟩
    -- a suitable map to centres exists
    have hmap : ∃ t ∈ good, ∑ v, |h v - h (cen t v)| ≤ A * n ∧ ∀ j < J0, w ∉ bad t j := by
      by_contra hno
      push Not at hno
      apply h2
      set bigS : Finset (Fin N) := {t | A * n < ∑ v, |h v - h (cen t v)|} with hbig
      have m1 : ∑ t ∈ goodᶜ, p t ≤ 1 / 4 := by
        have h5 : (∑ t ∈ goodᶜ, p t) * (κ * n) ≤ 10 * n / √d := by
          refine le_trans ?_ hpim
          rw [sum_mul]
          refine (sum_le_sum fun t ht => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ goodᶜ) fun t _ _ =>
              mul_nonneg (hp0 t) (Nat.cast_nonneg _))
          rw [mem_compl, hgooddef, mem_filter] at ht
          exact mul_le_mul_of_nonneg_left (not_le.1 fun hc => ht ⟨mem_univ _, hc⟩).le (hp0 t)
        have h6 : 40 / κ ≤ √d := by
          refine Real.le_sqrt_of_sq_le ?_
          exact (Nat.le_ceil _).trans (by exact_mod_cast (show d₅ ≤ d by omega))
        have hsq : 0 < √(d:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd0)
        have h7 : 10 * n / √d ≤ (1/4) * (κ * n) := by
          rw [div_le_iff₀ hsq]
          rw [div_le_iff₀ hκ] at h6
          have := mul_le_mul_of_nonneg_right h6 hnr.le
          linarith
        exact le_of_mul_le_mul_right (h5.trans h7) (by positivity)
      have m2 : ∑ t ∈ bigS, p t ≤ 1 / 4 := by
        have h5 : (∑ t ∈ bigS, p t) * (A * n) ≤ 4 * (B * n) := by
          have h8 := (hpsum h).trans (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ) ≤ 4))
          refine le_trans ?_ h8
          rw [sum_mul]
          refine (sum_le_sum fun t ht => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ bigS) fun t _ _ =>
              mul_nonneg (hp0 t) (sum_nonneg fun _ _ => abs_nonneg _))
          exact mul_le_mul_of_nonneg_left (mem_filter.1 ht).2.le (hp0 t)
        have h9 : 4 * (B * n) = (1/4) * (A * n) := by rw [hAdef]; ring
        have hA0 : 0 < A := by positivity
        exact le_of_mul_le_mul_right (h5.trans_eq h9) (by positivity)
      have m3 : 1 / 2 ≤ ∑ t ∈ good \ bigS, p t := by
        have h5 : ∑ t, p t ≤ ∑ t ∈ good \ bigS, p t + ∑ t ∈ goodᶜ, p t + ∑ t ∈ bigS, p t := by
          have h6 : (univ : Finset (Fin N)) = (good \ bigS ∪ goodᶜ) ∪ bigS := by
            ext t
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, true_iff]
            tauto
          have hun : ∀ X Y : Finset (Fin N), ∑ t ∈ X ∪ Y, p t ≤ ∑ t ∈ X, p t + ∑ t ∈ Y, p t := by
            intro X Y
            rw [← sum_union_inter]
            exact le_add_of_nonneg_right (sum_nonneg fun t _ => hp0 t)
          conv_lhs => rw [h6]
          exact (hun _ _).trans (add_le_add (hun _ _) le_rfl)
        linarith
      refine m3.trans ?_
      refine (sum_le_sum fun t ht => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := good) (t := bigS)) fun t _ _ =>
          mul_nonneg (hp0 t) (sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _))
      rw [Finset.mem_sdiff] at ht
      have hsmall : ∑ v, |h v - h (cen t v)| ≤ A * n :=
        not_lt.1 fun hc => ht.2 (mem_filter.2 ⟨mem_univ _, hc⟩)
      obtain ⟨j, hj, hjb⟩ := hno t ht.1 hsmall
      refine le_mul_of_one_le_right (hp0 t) ?_
      refine le_trans ?_ (single_le_sum (fun i _ =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) _) (mem_range.2 hj))
      rw [Set.indicator_of_mem (subset_toMeasurable _ _ hjb)]
    obtain ⟨t, _, hsmall, htest⟩ := hmap
    have hcomp := comparison hd0 hE w (m w) (fun e _ => hwn e) (hm.matching w) h hfeas (cen t)
      A H u lam α J0 hJ0 hH hu.le hsmall hAJ hα0 hα1 hlamK hαu (fun j hj => by
        by_contra hc
        exact htest j hj ⟨h, not_le.1 hc⟩) htail
    have hEV : ∫ y, valClamp lam d m y ∂costLaw n = ∫ y, penValue lam d y (m y) ∂costLaw n := by
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_cost n] with y hy
      exact valClamp_eq hm hy
    have hV : valClamp lam d m w - ∫ y, valClamp lam d m y ∂costLaw n < u * n := not_le.1 h3
    rw [hEV, valClamp_eq hm hwn] at hV
    have h5 : (d:ℝ) * minCost E w / n ≤ (∫ y, penCost lam d E y ∂costLaw n) / n + 6 * u := by
      rw [div_le_iff₀ hnr, add_mul, div_mul_cancel₀ _ hnr.ne', ← hJ]
      linarith
    exact absurd hw (not_lt.2 h5)
  have hexp : ∀ c : ℝ, c₀ ≤ c → Real.exp (-c * n) ≤ Real.exp (-c₀ * n) := fun c hc =>
    Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hc hnr.le; linarith)
  have hZ : (costLaw n).real Z = 0 := by
    have : costLaw n Z = 0 := ae_iff.1 (ae_nonneg_cost n)
    rw [measureReal_def, this, ENNReal.toReal_zero]
  have hP1 : (costLaw n).real P1 ≤ Real.exp (-c₀ * n) :=
    (hpr n d E (by omega) hdn hE).trans (hexp _ ((min_le_left _ _).trans (min_le_left _ _)))
  have hP3 : (costLaw n).real P3 ≤ Real.exp (-c₀ * n) :=
    (valClamp_concentration hlam hΔ hm hn u hu.le).trans (hexp _ (min_le_right _ _))
  have hmean := hmeanξ
  have hP2 : (costLaw n).real P2 ≤ 2 * J0 * Real.exp (-c₀ * n) := by
    have hind : ∀ t j, Integrable ((toMeasurable (costLaw n) (bad t j)).indicator
        (1 : (Fin n × Fin n → ℝ) → ℝ)) (costLaw n) := fun t j =>
      (integrable_const 1).indicator (measurableSet_toMeasurable _ _)
    have hΦi : Integrable Φ (costLaw n) :=
      integrable_finsetSum _ fun t _ =>
        (integrable_finsetSum _ fun j _ => hind t j).const_mul _
    have hΦ0 : 0 ≤ᵐ[costLaw n] Φ := ae_of_all _ fun w => sum_nonneg fun t _ =>
      mul_nonneg (hp0 t) (sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hΦ0 hΦi (1/2)
    have hΦint : ∫ w, Φ w ∂costLaw n ≤ J0 * Real.exp (-c₀ * n) := by
      rw [hΦdef, integral_finsetSum _ fun t _ => (integrable_finsetSum _ fun j _ => hind t j).const_mul _]
      have h5 : ∀ t ∈ good, ∫ w, p t * ∑ j ∈ range J0,
          (toMeasurable (costLaw n) (bad t j)).indicator 1 w ∂costLaw n
          ≤ p t * (J0 * Real.exp (-c₀ * n)) := by
        intro t ht
        rw [integral_const_mul, integral_finsetSum _ fun j _ => hind t j]
        refine mul_le_mul_of_nonneg_left ?_ (hp0 t)
        have h6 : ∀ j ∈ range J0, ∫ w, (toMeasurable (costLaw n) (bad t j)).indicator
            (1 : (Fin n × Fin n → ℝ) → ℝ) w ∂costLaw n ≤ Real.exp (-c₀ * n) := by
          intro j hj
          rw [integral_indicator_one (measurableSet_toMeasurable _ _), measureReal_def,
            measure_toMeasurable, ← measureReal_def]
          have hmean' : ∑ e ∈ E, |∫ w, m w e ∂costLaw n - α / d| ≤ ξj j * n :=
            hmean.trans (mul_le_mul_of_nonneg_right (inf'_le _ hj) hnr.le)
          have hcard : ((Finset.univ.image (cen t)).card : ℝ) ≤ κj j * n :=
            (mem_filter.1 ht).2.trans (mul_le_mul_of_nonneg_right (inf'_le _ hj) hnr.le)
          refine (htj j n d E ?_ hdn hE m hm α hα0 hα1 hmean' (cen t) hcard).trans
            (hexp _ ?_)
          · have : dj j ≤ d₂ := le_sup hj
            omega
          · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (inf'_le _ hj)
        refine (sum_le_sum h6).trans_eq ?_
        rw [sum_const, card_range, nsmul_eq_mul]
      refine (sum_le_sum h5).trans ?_
      rw [← sum_mul]
      refine mul_le_of_le_one_left (by positivity) ?_
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ good) fun t _ _ => hp0 t).trans_eq hp1
    change (1/2) * (costLaw n).real P2 ≤ _ at hmarkov
    linarith
  refine (real_union_five _ hsub).trans ?_
  have htot : (2 * J0 + 2 : ℝ) * Real.exp (-c₀ * n) ≤ Real.exp (-(c₀/2) * n) := by
    have h5 : Real.log (2 * (J0:ℝ) + 2) ≤ c₀ / 2 * n := by
      have h6 : 2 * Real.log (2 * (J0:ℝ) + 2) / c₀ ≤ n :=
        Nat.ceil_le.1 (show d₆ ≤ n by omega)
      rw [div_le_iff₀ hc₀] at h6
      linarith
    have h7 : (2 * J0 + 2 : ℝ) ≤ Real.exp (c₀ / 2 * n) := by
      calc (2 * J0 + 2 : ℝ) = Real.exp (Real.log (2 * (J0:ℝ) + 2)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 h5
    refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [measureReal_empty]
  linarith

/-- Theorem 1 of the article, given the limit for complete bipartite graphs, which is proved in `CompleteGraph/`. -/
theorem main (hK : CompleteGraphLimit) : MainStatement := by
  have hlocal := localRule_byDegree
  have hmom := moments_of_duality duality
  obtain ⟨M2, hM2⟩ := hmom 2
  have hconc : ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (n d : ℕ)
      (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n → IsRegular d E →
        (costLaw n).real {w | ε < |(d:ℝ) * minCost E w / n - Real.pi ^ 2 / 6|}
          ≤ Real.exp (-c * n) := by
    intro ε hε
    set u := min (ε / 12) 1 with hudef
    have hu : 0 < u := lt_min (by positivity) one_pos
    have hu1 : u ≤ 1 := min_le_right _ _
    have huε : 12 * u ≤ ε := by have := min_le_left (ε / 12) 1; linarith
    obtain ⟨lam, c, d₁, hlam, hc, hup⟩ := upper_and_compare hlocal u hu hu1
    -- the complete graph
    obtain ⟨d₂, hlim⟩ := Metric.tendsto_atTop.1 hK u hu
    set c₄ := 2 * u ^ 2 / lam ^ 2 with hc₄def
    have hc₄ : 0 < c₄ := by positivity
    set c₀ := min c c₄ with hc₀def
    have hc₀ : 0 < c₀ := lt_min hc hc₄
    set d₃ := ⌈Real.log (max M2 1 / u ^ 2) / c⌉₊
    set d₄ := ⌈2 * Real.log 3 / c₀⌉₊
    refine ⟨d₁ + d₂ + d₃ + d₄ + 1, c₀ / 2, by positivity, fun n d E hd hdn hE => ?_⟩
    have hd0 : 0 < d := by omega
    have hn : 0 < n := hd0.trans_le hdn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hdr : (0:ℝ) < d := by exact_mod_cast hd0
    set cK := (∫ y, penCost lam d (univ : Finset (Fin d × Fin d)) y ∂costLaw d) / d with hcK
    set mK := ∫ w, minCost (univ : Finset (Fin d × Fin d)) w ∂costLaw d with hmK
    set cE := (∫ y, penCost lam d E y ∂costLaw n) / n with hcE
    have hmKlim : |mK - Real.pi ^ 2 / 6| < u := by
      have := hlim d (by omega)
      rwa [Real.dist_eq] at this
    -- `E C_λ ≤ E C` on the complete graph
    have h1 : cK ≤ mK := by
      rw [hcK, div_le_iff₀ hdr, hmK, mul_comm, ← integral_const_mul]
      exact integral_mono (integrable_penCost hlam.le d univ)
        ((integrable_minCost univ).const_mul _)
        fun w => penCost_le_minCost hd0 isRegular_univ lam w
    -- and nearly conversely
    have h2 : mK ≤ cK + 7 * u := by
      set X : (Fin d × Fin d → ℝ) → ℝ := minCost univ with hX
      set S := {w : Fin d × Fin d → ℝ | cK + 6 * u < X w} with hS
      have hSm : MeasurableSet S := measurableSet_lt measurable_const (measurable_minCost _)
      have hSp : (costLaw d).real S ≤ Real.exp (-c * d) := by
        have h := (hup d d univ (by omega) le_rfl isRegular_univ).1
        refine le_of_eq_of_le ?_ h
        congr 1
        ext w
        rw [hS, hX]
        change cK + 6 * u < minCost univ w ↔ cK + 6 * u < (d:ℝ) * minCost univ w / d
        rw [mul_div_cancel_left₀ _ hdr.ne']
      have hX2 : ∫ w, X w ^ 2 ∂costLaw d ≤ max M2 1 := by
        have h := hM2 d d univ hd0 le_rfl isRegular_univ
        have : (fun w => ((d:ℝ) * minCost (univ : Finset (Fin d × Fin d)) w / d) ^ 2)
            = fun w => X w ^ 2 := by
          funext w; rw [mul_div_cancel_left₀ _ hdr.ne']
        rw [this] at h
        exact h.trans (le_max_left _ _)
      have hXi : Integrable X (costLaw d) := integrable_minCost _
      have hX2i : Integrable (fun w => X w ^ 2) (costLaw d) :=
        (memLp_minCost (n := d) univ 2 two_ne_zero).integrable_sq
      have hsmall : (costLaw d).real S * max M2 1 ≤ u ^ 2 := by
        have h3 : Real.log (max M2 1 / u ^ 2) ≤ c * d := by
          have h4 : Real.log (max M2 1 / u ^ 2) / c ≤ d :=
            Nat.ceil_le.1 (show d₃ ≤ d by omega)
          rw [div_le_iff₀ hc] at h4
          linarith
        have h5 : max M2 1 / u ^ 2 ≤ Real.exp (c * d) := by
          have h6 : 0 < max M2 1 / u ^ 2 :=
            div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (by positivity)
          calc max M2 1 / u ^ 2 = Real.exp (Real.log (max M2 1 / u ^ 2)) := (Real.exp_log h6).symm
            _ ≤ _ := Real.exp_le_exp.2 h3
        have h7 : Real.exp (-c * d) * max M2 1 ≤ u ^ 2 := by
          rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
          rwa [div_le_iff₀ (by positivity)] at h5
        exact (mul_le_mul_of_nonneg_right hSp (le_trans zero_le_one (le_max_right _ _))).trans h7
      -- Cauchy–Schwarz, in the form `X 1_S ≤ (t X² + 1_S / t) / 2`
      set t : ℝ := u / max M2 1 with ht
      have ht0 : 0 < t := div_pos hu (lt_of_lt_of_le one_pos (le_max_right _ _))
      have hpt : ∀ᵐ w ∂costLaw d, X w ≤ (cK + 6 * u)
          + (t * X w ^ 2 + S.indicator 1 w / t) / 2 := by
        have hck : 0 ≤ cK := by
          refine div_nonneg (integral_nonneg_of_ae ?_) hdr.le
          filter_upwards [ae_nonneg_cost d] with w hw
          exact penCost_nonneg hlam.le d univ hw
        filter_upwards [ae_nonneg_cost d] with w hw
        have hX0 : 0 ≤ X w := minCost_nonneg _ hw
        have hq : 0 ≤ t * X w ^ 2 := mul_nonneg ht0.le (sq_nonneg _)
        by_cases hwS : w ∈ S
        · rw [Set.indicator_of_mem hwS, Pi.one_apply]
          have h8 : 2 * X w ≤ t * X w ^ 2 + 1 / t := by
            have h9 : t * X w ^ 2 + 1 / t - 2 * X w = (t * X w - 1) ^ 2 / t := by
              field_simp; ring
            have h10 : 0 ≤ (t * X w - 1) ^ 2 / t := div_nonneg (sq_nonneg _) ht0.le
            linarith
          linarith
        · rw [Set.indicator_of_notMem hwS, zero_div, add_zero]
          have h8 : X w ≤ cK + 6 * u := not_lt.1 hwS
          linarith
      have hSi : Integrable (S.indicator (1 : (Fin d × Fin d → ℝ) → ℝ)) (costLaw d) :=
        (integrable_const 1).indicator hSm
      have h11 : Integrable (fun w => t * X w ^ 2 + S.indicator 1 w / t) (costLaw d) :=
        (hX2i.const_mul t).add (hSi.div_const t)
      have h12 : Integrable (fun w => (cK + 6 * u)
          + (t * X w ^ 2 + S.indicator 1 w / t) / 2) (costLaw d) :=
        (integrable_const _).add (h11.div_const 2)
      have h13 := integral_mono_ae hXi h12 hpt
      rw [integral_add (integrable_const _) (h11.div_const 2), integral_div,
        integral_add (hX2i.const_mul t) (hSi.div_const t), integral_const_mul, integral_div,
        integral_indicator_one hSm] at h13
      simp only [integral_const, probReal_univ, one_smul] at h13
      have h14 : t * ∫ w, X w ^ 2 ∂costLaw d ≤ u := by
        refine (mul_le_mul_of_nonneg_left hX2 ht0.le).trans_eq ?_
        rw [ht, div_mul_cancel₀]
        exact (lt_of_lt_of_le one_pos (le_max_right M2 1)).ne'
      have h15 : (costLaw d).real S / t ≤ u := by
        rw [div_le_iff₀ ht0, ht, mul_div_assoc', le_div_iff₀
          (lt_of_lt_of_le one_pos (le_max_right M2 1)), ← sq]
        exact hsmall
      change mK ≤ _ at h13
      linarith
    obtain ⟨hupE, hcmp⟩ := hup n d E (by omega) hdn hE
    have hcmp' := abs_le.1 hcmp
    set P1 := {w : Fin n × Fin n → ℝ | cE + 6 * u < (d:ℝ) * minCost E w / n}
    set P2 := {w : Fin n × Fin n → ℝ |
      u * n ≤ (-1) * (penPos lam d E w - ∫ y, penPos lam d E y ∂costLaw n)}
    set Z := {w : Fin n × Fin n → ℝ | ¬ ∀ e, 0 ≤ w e}
    have hsub : {w | ε < |(d:ℝ) * minCost E w / n - Real.pi ^ 2 / 6|}
        ⊆ Z ∪ P1 ∪ P2 ∪ ∅ ∪ ∅ := by
      intro w hw
      by_contra hout
      simp only [Set.mem_union, not_or] at hout
      obtain ⟨⟨⟨⟨hZ, h3⟩, h4⟩, _⟩, _⟩ := hout
      have hwn : ∀ e, 0 ≤ w e := not_not.1 hZ
      have h5 : (d:ℝ) * minCost E w / n ≤ cE + 6 * u := not_lt.1 h3
      have h6 : cE - u ≤ (d:ℝ) * minCost E w / n := by
        have h7 : (-1) * (penPos lam d E w - ∫ y, penPos lam d E y ∂costLaw n) < u * n :=
          not_le.1 h4
        have h8 : penPos lam d E w = penCost lam d E w := by
          unfold penPos; congr 1; funext e; exact max_eq_left (hwn e)
        rw [integral_congr_ae (penPos_ae lam d E), h8] at h7
        have h9 := penCost_le_minCost hd0 hE lam w
        have h10 : (∫ y, penCost lam d E y ∂costLaw n) = cE * n := by
          rw [hcE, div_mul_cancel₀ _ hnr.ne']
        rw [le_div_iff₀ hnr, sub_mul]
        linarith
      have h11 := abs_lt.1 hmKlim
      have : |(d:ℝ) * minCost E w / n - Real.pi ^ 2 / 6| ≤ 12 * u := by
        rw [abs_le]
        constructor <;> linarith [hcmp'.1, hcmp'.2, h11.1, h11.2]
      exact absurd hw (not_lt.2 (this.trans huε))
    have hexp : ∀ c' : ℝ, c₀ ≤ c' → Real.exp (-c' * n) ≤ Real.exp (-c₀ * n) := fun c' h =>
      Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right h hnr.le; linarith)
    have hZ : (costLaw n).real Z = 0 := by
      have : costLaw n Z = 0 := ae_iff.1 (ae_nonneg_cost n)
      rw [measureReal_def, this, ENNReal.toReal_zero]
    have hP1 : (costLaw n).real P1 ≤ Real.exp (-c₀ * n) := hupE.trans (hexp _ (min_le_left _ _))
    have hP2 : (costLaw n).real P2 ≤ Real.exp (-c₀ * n) :=
      (penPos_concentration hlam d E hn (-1) (Or.inr rfl) u hu.le).trans
        (hexp _ (min_le_right _ _))
    refine (real_union_five _ hsub).trans ?_
    have htot : 3 * Real.exp (-c₀ * n) ≤ Real.exp (-(c₀/2) * n) := by
      have h6 : 2 * Real.log 3 / c₀ ≤ n := Nat.ceil_le.1 (show d₄ ≤ n by omega)
      rw [div_le_iff₀ hc₀] at h6
      have h7 : (3:ℝ) ≤ Real.exp (c₀ / 2 * n) := by
        calc (3:ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [measureReal_empty]
    have := Real.exp_pos (-c₀ * n)
    linarith
  intro p hp1 hp ε hε
  obtain ⟨d₁, h1⟩ := lp_of_concentration hmom (Real.pi ^ 2 / 6) hconc p hp1 hp ε hε
  obtain ⟨d₂, c, hc, h2⟩ := hconc ε hε
  refine ⟨d₁ + d₂, c, hc, fun n d E hd hdn hE => ?_⟩
  have herr : RandomAssignment.err d E = fun w => (d:ℝ) * minCost E w / n - Real.pi ^ 2 / 6 := by
    funext w; unfold RandomAssignment.err; ring
  rw [herr]
  exact ⟨h1 n d E (by omega) hdn hE, h2 n d E (by omega) hdn hE⟩

end RandomAssignment.LocalRule
