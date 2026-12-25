module

public import HyperTours.Prob.CycleSum

/-!
# Forbidding short cycles is a mild conditioning (article, Lemma 4.1, parts 1 and 2)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace HyperTours

open Cyc Tours

variable {d : ℕ}

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance (d : ℕ) : IsProbabilityMeasure (marks d) := by unfold marks; infer_instance

lemma expMeasure_real_Iic {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Set.Iic t) = 1 - Real.exp (-t) := by
  have h := cdf_expMeasure_eq (r := 1) one_pos t
  rw [cdf_eq_real] at h
  simpa [ht] using h

lemma expMeasure_real_Ioi {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Set.Ioi t) = Real.exp (-t) := by
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, expMeasure_real_Iic ht]
  simp

/-! ## Harris' inequality for the marks above a threshold -/

section Harris

variable {E : Type*} [Fintype E] [DecidableEq E]

open Classical in
/-- The set of marks above `h`. -/
noncomputable def expensive (h : ℝ) (Y : E → ℝ) : Finset E := univ.filter fun e => h < Y e

lemma mem_expensive {h : ℝ} {Y : E → ℝ} {e : E} : e ∈ expensive h Y ↔ h < Y e := by
  classical
  simp [expensive]

/-- The events of the expensive set. -/
lemma measure_expensive (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ)
    (A : Finset (Finset E)) :
    (Measure.pi fun _ : E => μ).real {Y | expensive h Y ∈ A}
      = ∑ S ∈ A, (∏ e, if e ∈ S then μ.real (Set.Ioi h) else μ.real (Set.Iic h))
    ∧ MeasurableSet {Y : E → ℝ | expensive h Y ∈ A} := by
  have hfib : ∀ S : Finset E, {Y : E → ℝ | expensive h Y = S}
      = Set.pi Set.univ fun e => if e ∈ S then Set.Ioi h else Set.Iic h := by
    intro S
    ext Y
    rw [Set.mem_setOf_eq, Set.mem_univ_pi, Finset.ext_iff]
    refine forall_congr' fun e => ?_
    rw [mem_expensive]
    split_ifs with he
    · simp [he]
    · simp [he]
  have hm : ∀ S : Finset E, MeasurableSet {Y : E → ℝ | expensive h Y = S} := by
    intro S
    rw [hfib]
    refine MeasurableSet.univ_pi fun e => ?_
    split_ifs
    exacts [measurableSet_Ioi, measurableSet_Iic]
  have hU : {Y : E → ℝ | expensive h Y ∈ A} = ⋃ S ∈ A, {Y | expensive h Y = S} := by
    ext Y; simp
  refine ⟨?_, hU ▸ A.measurableSet_biUnion fun S _ => hm S⟩
  rw [hU, measureReal_biUnion_finset (fun S _ T _ hST => ?_) fun S _ => hm S]
  · refine sum_congr rfl fun S _ => ?_
    rw [hfib, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    refine prod_congr rfl fun e _ => ?_
    split_ifs <;> rfl
  · exact Set.disjoint_left.2 fun Y (h1 : expensive h Y = S) h2 => hST (h1.symm.trans h2)

/-- Two increasing events of the expensive set are positively correlated. -/
theorem harris (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (A B : Finset (Finset E))
    (hA : ∀ S T : Finset E, S ⊆ T → S ∈ A → T ∈ A)
    (hB : ∀ S T : Finset E, S ⊆ T → S ∈ B → T ∈ B) :
    (Measure.pi fun _ : E => μ).real {Y | expensive h Y ∈ A}
        * (Measure.pi fun _ : E => μ).real {Y | expensive h Y ∈ B}
      ≤ (Measure.pi fun _ : E => μ).real ({Y | expensive h Y ∈ A} ∩ {Y | expensive h Y ∈ B}) := by
  classical
  have hI : {Y : E → ℝ | expensive h Y ∈ A} ∩ {Y | expensive h Y ∈ B}
      = {Y | expensive h Y ∈ A ∩ B} := by ext Y; simp
  rw [hI, (measure_expensive μ h A).1, (measure_expensive μ h B).1,
    (measure_expensive μ h (A ∩ B)).1]
  set a := μ.real (Set.Ioi h) with ha
  set b := μ.real (Set.Iic h) with hb
  set w : Finset E → ℝ := fun S => ∏ e, if e ∈ S then a else b with hw
  have hw0 : 0 ≤ w := fun S => prod_nonneg fun e _ => by
    split_ifs
    exacts [measureReal_nonneg, measureReal_nonneg]
  have htot : ∑ S, w S = 1 := by
    have h1 := (measure_expensive (E := E) μ h univ).1
    simp only [mem_univ, Set.setOf_true, probReal_univ] at h1
    exact h1.symm
  have hmod : ∀ S T : Finset E, w S * w T ≤ w (S ⊓ T) * w (S ⊔ T) := by
    intro S T
    refine le_of_eq ?_
    simp only [hw, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    by_cases h1 : e ∈ S <;> by_cases h2 : e ∈ T <;> simp [h1, h2, mul_comm]
  set f : Finset E → ℝ := fun S => if S ∈ A then 1 else 0 with hf
  set g : Finset E → ℝ := fun S => if S ∈ B then 1 else 0 with hg
  have hmono : ∀ C : Finset (Finset E), (∀ S T : Finset E, S ⊆ T → S ∈ C → T ∈ C) →
      Monotone fun S => if S ∈ C then (1:ℝ) else 0 := by
    intro C hC S T hST
    beta_reduce
    by_cases h1 : S ∈ C
    · rw [if_pos h1, if_pos (hC S T hST h1)]
    · rw [if_neg h1]; split_ifs
      exacts [zero_le_one, le_rfl]
  have hf0 : 0 ≤ f := fun S => by
    by_cases h1 : S ∈ A <;> simp [hf, h1]
  have hg0 : 0 ≤ g := fun S => by
    by_cases h1 : S ∈ B <;> simp [hg, h1]
  have h := fkg (μ := w) (f := f) (g := g) hw0 hf0 hg0 (hmono A hA) (hmono B hB)
    hmod
  rw [htot, one_mul] at h
  have hsum : ∀ C : Finset (Finset E), ∑ S, w S * (if S ∈ C then (1:ℝ) else 0) = ∑ S ∈ C, w S := by
    intro C
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, univ_inter]
  have hfg : ∀ S, f S * g S = if S ∈ A ∩ B then (1:ℝ) else 0 := by
    intro S
    simp only [hf, hg, mem_inter]
    by_cases h1 : S ∈ A <;> by_cases h2 : S ∈ B <;> simp [h1, h2]
  simp only [hfg] at h
  rw [hsum] at h
  simp only [hf, hg] at h
  rwa [hsum, hsum] at h

end Harris

/-! ## The events of the cycles -/

/-- Every cycle of `Γ` has an expensive ordinary edge. -/
def allBroken (h : ℝ) (R : Finset (Sym2 (Cube d))) (Γ : Finset (Finset (Sym2 (Cube d)))) :
    Set (Sym2 (Cube d) → ℝ) := {Y | ∀ γ ∈ Γ, ∃ e ∈ γ, e ∉ R ∧ h < Y e}

open Classical in
lemma allBroken_eq (h : ℝ) (R : Finset (Sym2 (Cube d))) (Γ : Finset (Finset (Sym2 (Cube d)))) :
    allBroken h R Γ = {Y | expensive h Y ∈
      univ.filter fun S => ∀ γ ∈ Γ, ∃ e ∈ γ, e ∉ R ∧ e ∈ S} := by
  ext Y
  simp only [allBroken, Set.mem_setOf_eq, mem_filter, mem_univ, true_and, mem_expensive]

lemma measurableSet_allBroken (h : ℝ) (R : Finset (Sym2 (Cube d)))
    (Γ : Finset (Finset (Sym2 (Cube d)))) : MeasurableSet (allBroken h R Γ) := by
  classical
  rw [allBroken_eq]
  exact (measure_expensive (expMeasure 1) h _).2

lemma harris_broken (h : ℝ) (R : Finset (Sym2 (Cube d)))
    (Γ Γ' : Finset (Finset (Sym2 (Cube d)))) :
    (marks d).real (allBroken h R Γ) * (marks d).real (allBroken h R Γ')
      ≤ (marks d).real (allBroken h R (Γ ∪ Γ')) := by
  classical
  have hU : allBroken h R (Γ ∪ Γ') = allBroken h R Γ ∩ allBroken h R Γ' := by
    ext Y
    simp only [allBroken, Set.mem_setOf_eq, Set.mem_inter_iff, mem_union, or_imp, forall_and]
  have hup : ∀ Δ : Finset (Finset (Sym2 (Cube d))), ∀ S T : Finset (Sym2 (Cube d)), S ⊆ T →
      S ∈ (univ.filter fun S => ∀ γ ∈ Δ, ∃ e ∈ γ, e ∉ R ∧ e ∈ S) →
      T ∈ (univ.filter fun S => ∀ γ ∈ Δ, ∃ e ∈ γ, e ∉ R ∧ e ∈ S) := by
    intro Δ S T hST hS
    rw [mem_filter] at hS ⊢
    refine ⟨mem_univ _, fun γ hγ => ?_⟩
    obtain ⟨e, h1, h2, h3⟩ := hS.2 γ hγ
    exact ⟨e, h1, h2, hST h3⟩
  rw [hU, allBroken_eq, allBroken_eq]
  exact harris (expMeasure 1) h _ _ (hup Γ) (hup Γ')

/-- The probability that one cycle is broken. -/
lemma broken_one {h : ℝ} (h0 : 0 ≤ h) (R γ : Finset (Sym2 (Cube d))) :
    1 - h ^ #(γ \ R) ≤ (marks d).real (allBroken h R {γ}) := by
  classical
  have e : (allBroken h R {γ})ᶜ = Set.pi ((γ \ R : Finset (Sym2 (Cube d))) : Set (Sym2 (Cube d)))
      fun _ => Set.Iic h := by
    ext Y
    simp only [allBroken, mem_singleton, forall_eq, Set.mem_compl_iff, Set.mem_setOf_eq,
      not_exists, not_and, not_lt, Set.mem_pi, coe_sdiff, Set.mem_diff, mem_coe, Set.mem_Iic,
      and_imp]
  have h1 : (marks d).real (allBroken h R {γ})ᶜ ≤ h ^ #(γ \ R) := by
    have h2 : marks d (allBroken h R {γ})ᶜ = (expMeasure 1 (Set.Iic h)) ^ #(γ \ R) := by
      rw [e]
      have h3 : Set.pi ((γ \ R : Finset (Sym2 (Cube d))) : Set (Sym2 (Cube d)))
          (fun _ => Set.Iic h) = Set.pi Set.univ
            fun f => if f ∈ γ \ R then Set.Iic h else Set.univ := by
        ext Y
        rw [Set.mem_univ_pi, Set.mem_pi]
        refine forall_congr' fun f => ?_
        split_ifs with hf
        · exact ⟨fun H => H (mem_coe.2 hf), fun H _ => H⟩
        · exact ⟨fun _ => Set.mem_univ _, fun _ H => absurd (mem_coe.1 H) hf⟩
      rw [h3]
      unfold marks
      rw [Measure.pi_pi]
      have h4 : ∀ f, expMeasure 1 (if f ∈ γ \ R then Set.Iic h else Set.univ)
          = if f ∈ γ \ R then expMeasure 1 (Set.Iic h) else 1 := by
        intro f
        split_ifs
        exacts [rfl, measure_univ]
      rw [prod_congr rfl fun f _ => h4 f, prod_ite_mem, univ_inter, prod_const]
    rw [measureReal_def, h2, ENNReal.toReal_pow, ← measureReal_def, expMeasure_real_Iic h0]
    refine pow_le_pow_left₀ (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 h0))) ?_ _
    linarith [Real.add_one_le_exp (-h)]
  rw [measureReal_compl (measurableSet_allBroken _ _ _), probReal_univ] at h1
  linarith

/-- The product bound. -/
lemma broken_prod {h : ℝ} (h0 : 0 ≤ h) (R : Finset (Sym2 (Cube d)))
    (Γ Γ' : Finset (Finset (Sym2 (Cube d)))) (hsmall : ∀ γ ∈ Γ', h ^ #(γ \ R) ≤ 1/2) :
    (marks d).real (allBroken h R Γ) * Real.exp (-2 * ∑ γ ∈ Γ', h ^ #(γ \ R))
      ≤ (marks d).real (allBroken h R (Γ ∪ Γ')) := by
  induction Γ' using Finset.induction with
  | empty => simp
  | insert γ Γ' hγ ih =>
    have hγs : h ^ #(γ \ R) ≤ 1/2 := hsmall γ (mem_insert_self _ _)
    have hx0 : 0 ≤ h ^ #(γ \ R) := pow_nonneg h0 _
    have h1 : Real.exp (-2 * h ^ #(γ \ R)) ≤ (marks d).real (allBroken h R {γ}) := by
      refine le_trans ?_ (broken_one h0 R γ)
      set x := h ^ #(γ \ R)
      have h2 : Real.exp (-2 * x) ≤ (1 + 2 * x)⁻¹ := by
        rw [neg_mul, Real.exp_neg]
        refine inv_anti₀ (by linarith) ?_
        rw [add_comm]; exact Real.add_one_le_exp _
      refine h2.trans ?_
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    have h2 := harris_broken h R (Γ ∪ Γ') {γ}
    have h3 : Γ ∪ Γ' ∪ {γ} = Γ ∪ insert γ Γ' := by
      rw [union_assoc, union_comm Γ', ← insert_eq]
    rw [h3] at h2
    refine le_trans ?_ h2
    rw [sum_insert hγ, mul_add, Real.exp_add, mul_comm (Real.exp (-2 * h ^ #(γ \ R))),
      ← mul_assoc]
    exact mul_le_mul (ih fun δ hδ => hsmall δ (mem_insert_of_mem hδ)) h1
      (Real.exp_pos _).le measureReal_nonneg

/-! ## The condition `ℬ` -/

lemma noShort_eq (P : Params) (R : Finset (Sym2 (Cube d))) :
    noShort P d R = allBroken (P.h0 d) R (cycSets d (P.ℓ d)) := by
  classical
  ext Y
  set G := SimpleGraph.fromEdgeSet {e | e ∈ (Q d).edgeSet ∧ (e ∈ R ∨ Y e ≤ P.h0 d)} with hG
  have hGQ : G ≤ Q d := by
    intro a b hab
    rw [hG, SimpleGraph.fromEdgeSet_adj] at hab
    exact hab.1.1
  constructor
  · intro hY γ hγ
    unfold cycSets at hγ
    obtain ⟨v, w, hw, hl, rfl⟩ := (mem_filter.1 hγ).2
    by_contra hc
    push Not at hc
    have hedges : ∀ e ∈ w.edges, e ∈ G.edgeSet := by
      intro e he
      have hQ := w.edges_subset_edgeSet he
      rw [hG, SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨⟨hQ, ?_⟩, (Q d).not_isDiag_of_mem_edgeSet hQ⟩
      by_cases h : e ∈ R
      · exact Or.inl h
      · exact Or.inr (hc e (List.mem_toFinset.2 he) h)
    have := hY v (w.transfer G hedges) (hw.transfer hedges)
    rw [SimpleGraph.Walk.length_transfer] at this
    omega
  · intro hY v w hw
    by_contra hc
    have hmem : (w.mapLe hGQ).edges.toFinset ∈ cycSets d (P.ℓ d) := by
      unfold cycSets
      refine mem_filter.2 ⟨mem_univ _, v, w.mapLe hGQ, hw.mapLe hGQ, ?_, rfl⟩
      rw [SimpleGraph.Walk.length_map]; omega
    obtain ⟨e, he, heR, hlt⟩ := hY _ hmem
    rw [List.mem_toFinset, SimpleGraph.Walk.edges_mapLe_eq_edges] at he
    have h := w.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h
    rcases h.1.2 with h' | h'
    · exact heR h'
    · exact absurd h' (not_le.2 hlt)

/-- A cycle has an ordinary edge, since `R` is a matching. -/
lemma exists_ordinary {R : Finset (Sym2 (Cube d))} (hm : ∀ v, #{e ∈ R | v ∈ e} ≤ 1) {l : ℕ}
    {γ : Finset (Sym2 (Cube d))} (hγ : γ ∈ cycSets d l) :
    ∃ e ∈ γ, e ∉ R ∧ e ∈ (Q d).edgeSet := by
  classical
  unfold cycSets at hγ
  obtain ⟨v, w, hw, -, rfl⟩ := (mem_filter.1 hγ).2
  have h3 := hw.three_le_length
  have hn := hw.isTrail.edges_nodup
  cases w with
  | nil => simp at h3
  | @cons _ u _ h q =>
    cases q with
    | nil => simp at h3
    | @cons _ u' _ h' q' =>
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hn
      by_cases h1 : s(v, u) ∈ R
      · refine ⟨s(u, u'), by simp, fun h2 => ?_, h'⟩
        have := card_le_one.1 (hm u) _ (mem_filter.2 ⟨h1, Sym2.mem_mk_right _ _⟩)
          _ (mem_filter.2 ⟨h2, Sym2.mem_mk_left _ _⟩)
        exact hn.1.1 this
      · exact ⟨s(v, u), by simp, h1, h⟩

/-- Events which depend only on the marks of `I` are independent of the others. -/
lemma indep_broken (h : ℝ) (R I : Finset (Sym2 (Cube d)))
    (Γ : Finset (Finset (Sym2 (Cube d)))) (hΓ : ∀ γ ∈ Γ, ∀ e ∈ γ, e ∉ R → e ∉ I)
    (D : Set (Sym2 (Cube d) → ℝ)) (hD : MeasurableSet D)
    (hdep : ∀ Y Y' : Sym2 (Cube d) → ℝ, (∀ e ∈ I, Y e = Y' e) → (Y ∈ D ↔ Y' ∈ D)) :
    (marks d).real (D ∩ allBroken h R Γ)
      = (marks d).real D * (marks d).real (allBroken h R Γ) := by
  classical
  have hind : iIndepFun (fun (e : Sym2 (Cube d)) (Y : Sym2 (Cube d) → ℝ) => Y e) (marks d) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h2 := hind.indepFun_finset I Iᶜ disjoint_compl_right fun e => measurable_pi_apply e
  -- extend a vector on `J` by zero
  have hext : ∀ J : Finset (Sym2 (Cube d)),
      Measurable fun (z : J → ℝ) (e : Sym2 (Cube d)) => if he : e ∈ J then z ⟨e, he⟩ else 0 := by
    intro J
    refine measurable_pi_iff.2 fun e => ?_
    by_cases he : e ∈ J
    · simp only [dif_pos he]; exact measurable_pi_apply _
    · simp only [dif_neg he]; exact measurable_const
  set f := fun (J : Finset (Sym2 (Cube d))) (z : J → ℝ) (e : Sym2 (Cube d)) =>
    if he : e ∈ J then z ⟨e, he⟩ else 0 with hf
  have e1 : D = (fun Y (i : I) => Y i) ⁻¹' (f I ⁻¹' D) := by
    ext Y
    exact hdep _ _ fun e he => by simp only [hf, dif_pos he]
  have e2 : allBroken h R Γ = (fun Y (i : (Iᶜ : Finset (Sym2 (Cube d)))) => Y i) ⁻¹'
      (f Iᶜ ⁻¹' allBroken h R Γ) := by
    ext Y
    change (∀ γ ∈ Γ, ∃ e ∈ γ, e ∉ R ∧ h < Y e)
      ↔ ∀ γ ∈ Γ, ∃ e ∈ γ, e ∉ R ∧ h < f Iᶜ (fun i => Y i) e
    refine forall₂_congr fun γ hγ => exists_congr fun e => and_congr_right fun he =>
      and_congr_right fun heR => ?_
    have : e ∈ Iᶜ := mem_compl.2 (hΓ γ hγ e he heR)
    simp only [hf, dif_pos this]
  have h3 := h2.measure_inter_preimage_eq_mul _ _ (hD.preimage (hext I))
    ((measurableSet_allBroken h R Γ).preimage (hext Iᶜ))
  rw [← e1, ← e2] at h3
  rw [measureReal_def, h3, ENNReal.toReal_mul]
  rfl

/-- **Lemma 4.1 (1) and (2).** -/
theorem cond_bounds (P : Params) {s : ℝ} (hP : P.Valid s) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ R, Admissible P d R → 0 < (marks d).real (noShort P d R) ∧
      ∀ (I : Finset (Sym2 (Cube d))) (D : Set (Sym2 (Cube d) → ℝ)), MeasurableSet D →
        (∀ Y Y' : Sym2 (Cube d) → ℝ, (∀ e ∈ I, Y e = Y' e) → (Y ∈ D ↔ Y' ∈ D)) →
        (condMarks P d R).real D
          ≤ (marks d).real D * Real.exp (C * #I * (d:ℝ) ^ (-(3/2) : ℝ)) := by
  classical
  obtain ⟨C, hC, hev⟩ := cycle_sum P hP
  have hsm : ∀ᶠ d : ℕ in atTop, C * (d:ℝ) ^ (-(3/2) : ℝ) ≤ 1 / 2 := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 3/2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := h.const_mul C
    rw [mul_zero] at h2
    exact h2.eventually (Iic_mem_nhds (by norm_num))
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hev, hsm] with d hd hsmd R hR
  have h0 : 0 ≤ P.h0 d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set h := P.h0 d with hh
  set Γ := cycSets d (P.ℓ d) with hΓ
  have hsmall : ∀ γ ∈ Γ, h ^ #(γ \ R) ≤ 1/2 := by
    intro γ hγ
    obtain ⟨e, he, heR, heQ⟩ := exists_ordinary hR.matching hγ
    refine le_trans ?_ (le_trans (hd R hR e heQ heR) hsmd)
    exact single_le_sum (f := fun γ => h ^ #(γ \ R)) (fun _ _ => pow_nonneg h0 _)
      (mem_filter.2 ⟨hγ, he⟩)
  have hB : noShort P d R = allBroken h R Γ := noShort_eq P R
  have hpos : 0 < (marks d).real (noShort P d R) := by
    have h1 := broken_prod h0 R ∅ Γ hsmall
    have h2 : allBroken h R (∅ : Finset (Finset (Sym2 (Cube d)))) = Set.univ := by
      ext Y; simp [allBroken]
    rw [h2, probReal_univ, one_mul, empty_union] at h1
    rw [hB]
    exact (Real.exp_pos _).trans_le h1
  refine ⟨hpos, fun I D hDm hdep => ?_⟩
  set Γ2 := Γ.filter fun γ => ∃ e ∈ γ, e ∉ R ∧ e ∈ I with hΓ2
  set Γ1 := Γ.filter fun γ => ¬ ∃ e ∈ γ, e ∉ R ∧ e ∈ I with hΓ1
  have hΓu : Γ1 ∪ Γ2 = Γ := by
    rw [union_comm]; exact filter_union_filter_not_eq _ _
  have h1 := broken_prod h0 R Γ1 Γ2 fun γ hγ => hsmall γ (mem_filter.1 hγ).1
  rw [hΓu, ← hB] at h1
  have h2 : (marks d).real (noShort P d R ∩ D)
      ≤ (marks d).real D * (marks d).real (allBroken h R Γ1) := by
    have h3 := indep_broken h R I Γ1 (fun γ hγ e he heR heI =>
      (mem_filter.1 hγ).2 ⟨e, he, heR, heI⟩) D hDm hdep
    rw [← h3, Set.inter_comm]
    refine measureReal_mono (Set.inter_subset_inter_right _ ?_)
    rw [hB]
    exact fun Y hY γ hγ => hY γ (mem_filter.1 hγ).1
  have h4 : ∑ γ ∈ Γ2, h ^ #(γ \ R) ≤ #I * (C * (d:ℝ) ^ (-(3/2) : ℝ)) := by
    set I' := I.filter fun e => e ∉ R ∧ e ∈ (Q d).edgeSet with hI'
    have h5 : ∑ γ ∈ Γ2, h ^ #(γ \ R) ≤ ∑ e ∈ I', ∑ γ ∈ Γ with e ∈ γ, h ^ #(γ \ R) := by
      have h6 : ∀ γ ∈ Γ2, h ^ #(γ \ R) ≤ ∑ e ∈ I', if e ∈ γ then h ^ #(γ \ R) else 0 := by
        intro γ hγ
        obtain ⟨hγΓ, e, he, heR, heI⟩ := mem_filter.1 hγ
        have heQ : e ∈ (Q d).edgeSet := by
          have h7 := hγΓ
          rw [hΓ] at h7
          unfold cycSets at h7
          obtain ⟨v, w, -, -, rfl⟩ := (mem_filter.1 h7).2
          exact w.edges_subset_edgeSet (List.mem_toFinset.1 he)
        refine le_trans (le_of_eq (ite_eq_left he).symm)
          (single_le_sum (f := fun e => if e ∈ γ then h ^ #(γ \ R) else 0)
            (fun _ _ => by split_ifs; exacts [pow_nonneg h0 _, le_rfl])
            (mem_filter.2 ⟨heI, heR, heQ⟩))
      refine (sum_le_sum h6).trans ?_
      rw [sum_comm]
      refine sum_le_sum fun e _ => ?_
      refine (sum_le_sum_of_subset_of_nonneg (show Γ2 ⊆ Γ from filter_subset _ _)
        fun _ _ _ => ?_).trans_eq (sum_filter _ _).symm
      split_ifs; exacts [pow_nonneg h0 _, le_rfl]
    refine h5.trans ((sum_le_card_nsmul I' _ (C * (d:ℝ) ^ (-(3/2) : ℝ)) fun e he => ?_).trans ?_)
    · obtain ⟨-, heR, heQ⟩ := mem_filter.1 he
      exact hd R hR e heQ heR
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _)
        (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  unfold condMarks
  have hBm : MeasurableSet (noShort P d R) := hB ▸ measurableSet_allBroken _ _ _
  have hcond : ((marks d)[|noShort P d R]).real D
      = ((marks d).real (noShort P d R))⁻¹ * (marks d).real (noShort P d R ∩ D) := by
    rw [measureReal_def, cond_apply hBm, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  rw [hcond, inv_mul_le_iff₀ hpos]
  refine h2.trans ?_
  set S := ∑ γ ∈ Γ2, h ^ #(γ \ R) with hS
  have h8 : (marks d).real (allBroken h R Γ1)
      ≤ (marks d).real (noShort P d R) * Real.exp (2 * S) := by
    have h9 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * S)).le
    rwa [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h9
  have h10 : Real.exp (2 * S) ≤ Real.exp (2 * C * #I * (d:ℝ) ^ (-(3/2) : ℝ)) := by
    refine Real.exp_le_exp.2 ?_
    have : 2 * C * #I * (d:ℝ) ^ (-(3/2) : ℝ) = 2 * (#I * (C * (d:ℝ) ^ (-(3/2) : ℝ))) := by ring
    linarith
  refine (mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_left h10
    measureReal_nonneg)) measureReal_nonneg).trans_eq ?_
  ring

end HyperTours
