module

public import Tours.Quantile
public import Tours.Concentration
public import Tours.Expansion

/-!
# Splitting the costs (Section 6)

The exponential variable of an edge is the minimum of independent exponential variables: a
primary one, those of the array, and those of the auxiliary graphs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Tours

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

lemma exp_Ioi {t : ℝ} (ht : 0 ≤ t) : (expMeasure 1).real (Set.Ioi t) = Real.exp (-t) := by
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, exp_Iic ht]; ring

section min
variable {ι : Type*} [Fintype ι]

/-- The normalised minimum of exponential variables with rates `r`. -/
noncomputable def ymin (r : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) (ω : ι → ℝ) : ℝ :=
  (∑ i ∈ S, r i) * S.inf' hS fun i => ω i / r i

lemma measurable_ymin (r : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    Measurable (ymin r S hS) := by
  refine Measurable.const_mul ?_ _
  refine measurable_of_Ioi fun t => ?_
  have : (fun ω : ι → ℝ => S.inf' hS fun i => ω i / r i) ⁻¹' Set.Ioi t
      = ⋂ i ∈ S, {ω | t < ω i / r i} := by
    ext ω; simp [lt_inf'_iff]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply i).div_const _)

/-- The minimum of independent exponential variables is exponential. -/
lemma map_ymin {r : ι → ℝ} (hr : ∀ i, 0 < r i) (S : Finset ι) (hS : S.Nonempty) :
    (Measure.pi fun _ : ι => expMeasure 1).map (ymin r S hS) = expMeasure 1 := by
  classical
  set P : Measure (ι → ℝ) := Measure.pi fun _ => expMeasure 1 with hP
  have hm := measurable_ymin r S hS
  have hp : IsProbabilityMeasure (P.map (ymin r S hS)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp [hP]⟩
  have hR : 0 < ∑ i ∈ S, r i := sum_pos (fun i _ => hr i) hS
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (P.map (ymin r S hS)).real _ = (expMeasure 1).real _
  rw [map_measureReal_apply hm measurableSet_Iic]
  have hiff : ∀ (t : ℝ) (ω : ι → ℝ), t < ymin r S hS ω ↔
      ∀ i ∈ S, r i * (t / ∑ i ∈ S, r i) < ω i := by
    intro t ω
    unfold ymin
    rw [mul_comm, ← div_lt_iff₀ hR, lt_inf'_iff]
    refine forall₂_congr fun i _ => ?_
    rw [lt_div_iff₀ (hr i), mul_comm]
  by_cases ht : 0 ≤ t
  · have h1 : P.real (ymin r S hS ⁻¹' Set.Ioi t) = Real.exp (-t) := by
      have h2 : ymin r S hS ⁻¹' Set.Ioi t
          = Set.pi Set.univ fun i => if i ∈ S then Set.Ioi (r i * (t / ∑ i ∈ S, r i)) else Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioi, hiff, Set.mem_univ_pi]
        refine forall_congr' fun i => ?_
        by_cases h : i ∈ S <;> simp [h]
      rw [h2, measureReal_def, hP, Measure.pi_pi, ENNReal.toReal_prod]
      have h3 : ∀ i, ((expMeasure 1) (if i ∈ S then Set.Ioi (r i * (t / ∑ i ∈ S, r i))
          else Set.univ)).toReal = if i ∈ S then Real.exp (-(r i * (t / ∑ i ∈ S, r i))) else 1 := by
        intro i; split_ifs
        · exact exp_Ioi (mul_nonneg (hr i).le (by positivity))
        · rw [measure_univ, ENNReal.toReal_one]
      simp_rw [h3]
      rw [prod_ite_mem, univ_inter, ← Real.exp_sum]
      congr 1
      rw [sum_neg_distrib, ← sum_mul]; field_simp
    have h2 : ymin r S hS ⁻¹' Set.Iic t = (ymin r S hS ⁻¹' Set.Ioi t)ᶜ := by ext ω; simp
    rw [h2, probReal_compl_eq_one_sub (hm measurableSet_Ioi), h1, exp_Iic ht]
  · have h1 : (expMeasure 1).real (Set.Iic t) = 0 := by
      rw [measureReal_def, measure_mono_null _ (ae_iff.1 exp_ae_nonneg)]; · rfl
      intro x (hx : x ≤ t); exact not_le.2 (hx.trans_lt (not_le.1 ht))
    have h2 : P (ymin r S hS ⁻¹' Set.Iic t) = 0 := by
      have h3 : ∀ᵐ ω ∂P, ∀ i, 0 ≤ ω i := ae_all_iff.2 fun i =>
        (measurePreserving_eval (fun _ : ι => expMeasure 1) i).quasiMeasurePreserving.ae
          exp_ae_nonneg
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h3)
      intro hpos
      have h4 : 0 ≤ ymin r S hS ω := mul_nonneg hR.le
        (le_inf' _ _ fun i _ => div_nonneg (hpos i) (hr i).le)
      have h5 : ymin r S hS ω ≤ t := hω
      linarith [not_le.1 ht]
    rw [h1, measureReal_def, h2]; rfl

end min

/-! ## The sample space -/

/-- The indices of the variables: primary, array, first graph, other graphs. -/
abbrev Idx (n k m : ℕ) := Sym2 (Fin n) ⊕ ((Fin k × Fin n × Fin n) ⊕
  (Sym2 (Fin n) ⊕ (Fin m × Sym2 (Fin n))))

/-- The sample space. -/
abbrev Smp (n k m : ℕ) := (Sym2 (Fin n) → ℝ) × ((Fin k × Fin n × Fin n → ℝ) ×
  ((Sym2 (Fin n) → ℝ) × (Fin m → Sym2 (Fin n) → ℝ)))

/-- Independent exponential variables. -/
noncomputable def smpLaw (n k m : ℕ) : Measure (Smp n k m) :=
  (Measure.pi fun _ => expMeasure 1).prod ((Measure.pi fun _ => expMeasure 1).prod
    ((Measure.pi fun _ => expMeasure 1).prod
      (Measure.pi fun _ => Measure.pi fun _ => expMeasure 1)))

instance (n k m : ℕ) : IsProbabilityMeasure (smpLaw n k m) := by unfold smpLaw; infer_instance

variable {n k m : ℕ}

/-- All the variables as one family. -/
def asm (x : Smp n k m) : Idx n k m → ℝ :=
  Sum.elim x.1 (Sum.elim x.2.1 (Sum.elim x.2.2.1 fun q => x.2.2.2 q.1 q.2))

lemma mp_sum {A B : Type*} [Fintype A] [Fintype B] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun x : (A → ℝ) × (B → ℝ) => Sum.elim x.1 x.2)
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  have h := measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ B => ν)
  convert h using 1
  ext x s; cases s <;> rfl

lemma mp_asm : MeasurePreserving (asm (n := n) (k := k) (m := m)) (smpLaw n k m)
    (Measure.pi fun _ => expMeasure 1) := by
  have h1 := (mp_sum (A := Sym2 (Fin n)) (B := Fin m × Sym2 (Fin n)) (expMeasure 1)).comp
    ((MeasurePreserving.id (Measure.pi fun _ : Sym2 (Fin n) => expMeasure 1)).prod
      (mp_curry (A := Fin m) (B := Sym2 (Fin n)) (expMeasure 1)))
  have h2 := (mp_sum (A := Fin k × Fin n × Fin n)
    (B := Sym2 (Fin n) ⊕ (Fin m × Sym2 (Fin n))) (expMeasure 1)).comp
    ((MeasurePreserving.id (Measure.pi fun _ : Fin k × Fin n × Fin n => expMeasure 1)).prod h1)
  exact (mp_sum (A := Sym2 (Fin n)) (expMeasure 1)).comp
    ((MeasurePreserving.id (Measure.pi fun _ : Sym2 (Fin n) => expMeasure 1)).prod h2)

/-- The edge to which a variable belongs. -/
def ekey : Idx n k m → Sym2 (Fin n)
  | .inl e => e
  | .inr (.inl q) => s(q.2.1, q.2.2)
  | .inr (.inr (.inl e)) => e
  | .inr (.inr (.inr q)) => q.2

/-- The rates. -/
noncomputable def rate (n k m : ℕ) (θ : ℝ) : Idx n k m → ℝ
  | .inl _ => 1 - θ
  | .inr (.inl _) => θ / (4 * k)
  | .inr (.inr (.inl _)) => θ / 4
  | .inr (.inr (.inr _)) => θ / (4 * m)

/-- The variables of an edge. -/
def blk (e : Sym2 (Fin n)) : Finset (Idx n k m) := {i | ekey i = e}

lemma blk_nonempty (e : Sym2 (Fin n)) : (blk (k := k) (m := m) e).Nonempty :=
  ⟨.inl e, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

variable {θ : ℝ}

lemma rate_pos (h0 : 0 < θ) (h1 : θ < 1) (hk : 0 < k) (hm : 0 < m) (i : Idx n k m) :
    0 < rate n k m θ i := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rcases i with e | q | e | q <;> simp only [rate]
  · linarith
  · positivity
  · positivity
  · positivity

/-- The exponential variable of an edge. -/
noncomputable def Ye (θ : ℝ) (x : Smp n k m) (e : Sym2 (Fin n)) : ℝ :=
  ymin (rate n k m θ) (blk e) (blk_nonempty e) (asm x)

/-- The variables of the edges are independent exponential variables. -/
theorem mp_Ye (h0 : 0 < θ) (h1 : θ < 1) (hk : 0 < k) (hm : 0 < m) :
    MeasurePreserving (Ye (n := n) (k := k) (m := m) θ) (smpLaw n k m)
      (Measure.pi fun _ => expMeasure 1) := by
  have hr := rate_pos (n := n) h0 h1 hk hm
  set f : Sym2 (Fin n) → (Idx n k m → ℝ) → ℝ :=
    fun e => ymin (rate n k m θ) (blk e) (blk_nonempty e) with hf
  have hfm : ∀ e, Measurable (f e) := fun e => measurable_ymin _ _ _
  have hind : iIndepFun f (Measure.pi fun _ : Idx n k m => expMeasure 1) := by
    refine indep_blocks (fun e => blk e) (fun e e' h => ?_) f hfm fun e ω ω' h => ?_
    · change Disjoint (blk e) (blk e')
      rw [disjoint_left]; intro i hi hi'
      exact h ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2)
    · simp only [hf, ymin]
      congr 1
      exact inf'_congr _ rfl fun i hi => by rw [h i hi]
  have h2 : MeasurePreserving (fun (ω : Idx n k m → ℝ) e => f e ω)
      (Measure.pi fun _ => expMeasure 1) (Measure.pi fun _ => expMeasure 1) := by
    refine ⟨measurable_pi_iff.2 hfm, ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun e => (hfm e).aemeasurable).1 hind]
    congr 1; ext1 e
    exact map_ymin hr _ _
  exact h2.comp mp_asm

lemma sum_rate {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) (hk : 0 < k) (hm : 0 < m) :
    ∑ i ∈ blk (k := k) (m := m) e, rate n k m θ i = 1 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold blk
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [ekey, rate]
  have a1 : ∑ x : Sym2 (Fin n), (if x = e then 1 - θ else 0) = 1 - θ := by simp
  have a3 : ∑ x : Sym2 (Fin n), (if x = e then θ / 4 else 0) = θ / 4 := by simp
  have a4 : ∑ x : Fin m × Sym2 (Fin n), (if x.2 = e then θ / (4 * m) else 0) = θ / 4 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have a2 : ∑ x : Fin k × Fin n × Fin n, (if s(x.2.1, x.2.2) = e then θ / (4 * k) else 0)
      = θ / 2 := by
    rw [Fintype.sum_prod_type]
    have : ∑ y : Fin n × Fin n, (if s(y.1, y.2) = e then θ / (4 * k) else 0)
        = 2 * (θ / (4 * k)) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 1
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa using he
        have : (univ.filter fun y : Fin n × Fin n => s(y.1, y.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨u, v⟩
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
          exact Sym2.eq_iff
        rw [this, card_pair (by simp [hab])]; norm_num
    rw [sum_congr rfl fun ℓ _ => this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have total : (∑ x : Sym2 (Fin n), (if x = e then 1 - θ else 0))
      + ((∑ x : Fin k × Fin n × Fin n, (if s(x.2.1, x.2.2) = e then θ / (4 * k) else 0))
        + ((∑ x : Sym2 (Fin n), (if x = e then θ / 4 else 0))
          + ∑ x : Fin m × Sym2 (Fin n), (if x.2 = e then θ / (4 * m) else 0))) = 1 := by
    rw [a1, a2, a3, a4]; ring
  convert total using 0
  refine Eq.congr ?_ rfl
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)) <;>
    exact sum_congr rfl fun x _ => if_congr Iff.rfl rfl rfl

/-- An edge can be paid for with any of its variables. -/
lemma Ye_le (h0 : 0 < θ) (h1 : θ < 1) (hk : 0 < k) (hm : 0 < m) (x : Smp n k m)
    (i : Idx n k m) (hi : ¬ (ekey i).IsDiag) :
    Ye θ x (ekey i) ≤ asm x i / rate n k m θ i := by
  unfold Ye ymin
  rw [sum_rate hi hk hm, one_mul]
  exact inf'_le (fun i => asm x i / rate n k m θ i) (by simp [blk])

lemma Ye_nonneg (h0 : 0 < θ) (h1 : θ < 1) (hk : 0 < k) (hm : 0 < m) {x : Smp n k m}
    (hx : ∀ i, 0 ≤ asm x i) (e : Sym2 (Fin n)) : 0 ≤ Ye θ x e :=
  mul_nonneg (sum_nonneg fun i _ => (rate_pos h0 h1 hk hm i).le)
    (le_inf' _ _ fun i _ => div_nonneg (hx i) (rate_pos h0 h1 hk hm i).le)

/-- The costs built from the sample. -/
noncomputable def zOf (ρ : Measure ℝ) (θ : ℝ) (x : Smp n k m) (e : Sym2 (Fin n)) : ℝ :=
  gF ρ (Ye θ x e)

lemma mp_gF {s : ℝ} {ρ : Measure ℝ} (h : IsCostLaw s ρ) {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun (y : ι → ℝ) e => gF ρ (y e)) (Measure.pi fun _ => expMeasure 1)
      (Measure.pi fun _ => ρ) := by
  have := h.prob
  exact measurePreserving_pi _ _ fun _ => ⟨(gF_mono h).measurable, map_gF h⟩

/-- The costs have the law of Theorem 1. -/
theorem mp_zOf {s : ℝ} {ρ : Measure ℝ} (h : IsCostLaw s ρ) (h0 : 0 < θ) (h1 : θ < 1)
    (hk : 0 < k) (hm : 0 < m) :
    MeasurePreserving (zOf (n := n) (k := k) (m := m) ρ θ) (smpLaw n k m) (costs n ρ) :=
  (mp_gF h).comp (mp_Ye h0 h1 hk hm)

/-! ## Sections -/

/-- If the section over `x` depends on `x` through a finite-valued function, the probability of
the product set is at most the largest probability of a section. -/
lemma section_bound {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype T]
    [MeasurableSpace T] [MeasurableSingletonClass T] {P : Measure X} {R : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {τ : X → T} (hτ : Measurable τ)
    (E : T → Set Y) {ε : ℝ} (hε : 0 ≤ ε) (hE : ∀ t, R.real (E t) ≤ ε) :
    (P.prod R).real {q | q.2 ∈ E (τ q.1)} ≤ ε := by
  have h1 : {q : X × Y | q.2 ∈ E (τ q.1)} = ⋃ t ∈ (univ : Finset T), (τ ⁻¹' {t}) ×ˢ E t := by
    ext q; simp
  rw [h1]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h2 : ∀ t ∈ (univ : Finset T), (P.prod R).real ((τ ⁻¹' {t}) ×ˢ E t)
      ≤ P.real (τ ⁻¹' {t}) * ε := fun t _ => by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_left (hE t) ENNReal.toReal_nonneg
  refine (sum_le_sum h2).trans ?_
  rw [← sum_mul]
  have h3 : ∑ t : T, P.real (τ ⁻¹' {t}) = 1 := by
    rw [← measureReal_biUnion_finset (fun t _ t' _ h => ?_) fun t _ => hτ (measurableSet_singleton t)]
    · have : (⋃ t ∈ (univ : Finset T), τ ⁻¹' {t}) = Set.univ := by ext x; simp
      rw [this]; simp
    · rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      exact h ((Set.mem_singleton_iff.1 hx).symm.trans (Set.mem_singleton_iff.1 hx'))
  rw [h3, one_mul]

end Tours
