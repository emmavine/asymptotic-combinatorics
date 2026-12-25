module

public import HyperTours.Prob.LocalRuleProof

/-!
# McDiarmid's inequality for the blocks of marks at the even vertices
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace HyperTours

open Tours

lemma block_tail {d : ℕ} (hd1 : 1 ≤ d) (F : (Sym2 (Cube d) → ℝ) → ℝ) (hF : Measurable F)
    (hdep : ∀ Y Y' : Sym2 (Cube d) → ℝ, (∀ e ∈ (Q d).edgeSet, Y e = Y' e) → F Y = F Y')
    {c : ℝ} (hc : 0 < c)
    (hbdd : ∀ v : Cube d, isEvenV v → ∀ Y Y' : Sym2 (Cube d) → ℝ,
      (∀ e, v ∉ e → Y e = Y' e) → |F Y - F Y'| ≤ c)
    {a : ℝ} (ha : 0 ≤ a) :
    (marks d).real {Y | a ≤ F Y - ∫ W, F W ∂marks d}
      ≤ Real.exp (-(2 * a ^ 2) / ((2 ^ d / 2) * c ^ 2)) := by
  classical
  have : IsProbabilityMeasure (marks d) := by infer_instance
  -- the blocks of marks
  set n := Fintype.card (Ev d) with hn
  have hncard : (n:ℝ) = 2 ^ d / 2 := card_Ev hd1
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by rw [hncard]; positivity
    exact_mod_cast this
  set idx := Fintype.equivFin (Ev d) with hidx
  set ρ1 : Measure (Fin d → ℝ) := Measure.pi fun _ => expMeasure 1 with hρ1
  have hρ1p : IsProbabilityMeasure ρ1 := by rw [hρ1]; infer_instance
  set asm : (Fin n → Fin d → ℝ) → Sym2 (Cube d) → ℝ := fun x e =>
    Function.extend (Ed.ed (d := d)) (fun a : Ed d => x (idx a.1) a.2) (fun _ => 0) e with hasm
  have hasm_ed : ∀ x (a : Ed d), asm x a.ed = x (idx a.1) a.2 := fun x a =>
    ed_injective.extend_apply _ _ _
  have hasm0 : ∀ x e, (¬ ∃ a : Ed d, a.ed = e) → asm x e = 0 := fun x e h =>
    Function.extend_apply' _ _ _ h
  have hedgeSet : ∀ e ∈ (Q d).edgeSet, ∃ a : Ed d, a.ed = e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨i, hi⟩ := (adj_iff_update u v).1 he
      have hv : v = flipAt i u := hi
      by_cases hu : isEvenV u
      · exact ⟨(⟨u, hu⟩, i), by unfold Ed.ed Ed.src Ed.tgt; rw [hv]⟩
      · have hv' : isEvenV v := by rw [hv, isEvenV_flipAt]; exact hu
        refine ⟨(⟨v, hv'⟩, i), ?_⟩
        change s(v, flipAt i v) = s(u, v)
        rw [hv, flipAt_flipAt, Sym2.eq_swap]
  have hasmm : Measurable asm := by
    refine measurable_pi_iff.2 fun e => ?_
    by_cases h : ∃ a : Ed d, a.ed = e
    · obtain ⟨a, rfl⟩ := h
      simp only [hasm_ed]
      exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · simp only [hasm0 _ _ h]; exact measurable_const
  set rs : (Sym2 (Cube d) → ℝ) → (Fin n → Fin d → ℝ) := fun W i j => W (Ed.ed (idx.symm i, j))
    with hrs
  have hrsm : Measurable rs :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hrsmp : MeasurePreserving rs (marks d) (Measure.pi fun _ => ρ1) := by
    have hinj : Function.Injective fun p : Fin n × Fin d => Ed.ed (idx.symm p.1, p.2) := by
      intro p q h
      have h2 := ed_injective h
      simp only [Prod.mk.injEq] at h2
      exact Prod.ext (idx.symm.injective h2.1) h2.2
    have h1 := mp_inj (expMeasure 1) hinj
    have h2 : MeasurePreserving (fun (x : Fin n × Fin d → ℝ) (i : Fin n) (j : Fin d) => x (i, j))
        (Measure.pi fun _ => expMeasure 1) (Measure.pi fun _ => ρ1) := by
      have hm : Measurable fun (x : Fin n × Fin d → ℝ) (i : Fin n) (j : Fin d) => x (i, j) :=
        measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply _
      refine ⟨hm, ?_⟩
      symm
      refine Measure.pi_eq fun t ht => ?_
      have hu : MeasurePreserving (fun (x : Fin n → Fin d → ℝ) (p : Fin n × Fin d) => x p.1 p.2)
          (Measure.pi fun _ => ρ1) (Measure.pi fun _ => expMeasure 1) := by
        have hm' : Measurable fun (x : Fin n → Fin d → ℝ) (p : Fin n × Fin d) => x p.1 p.2 :=
          measurable_pi_iff.2 fun p => (measurable_pi_apply _).comp (measurable_pi_apply _)
        refine ⟨hm', ?_⟩
        symm
        refine Measure.pi_eq fun t' ht' => ?_
        rw [Measure.map_apply hm' (MeasurableSet.univ_pi ht')]
        have e : (fun (x : Fin n → Fin d → ℝ) (p : Fin n × Fin d) => x p.1 p.2) ⁻¹'
              (Set.pi Set.univ t')
            = Set.pi Set.univ fun i => Set.pi Set.univ fun j => t' (i, j) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
        rw [e, Measure.pi_pi]
        simp only [hρ1, Measure.pi_pi]
        rw [Fintype.prod_prod_type]
      rw [← hu.map_eq, Measure.map_map hm hu.measurable]
      have e : (fun (x : Fin n × Fin d → ℝ) (i : Fin n) (j : Fin d) => x (i, j)) ∘
          (fun (x : Fin n → Fin d → ℝ) (p : Fin n × Fin d) => x p.1 p.2) = id := rfl
      rw [e, Measure.map_id, Measure.pi_pi]
    exact h2.comp h1
  set f : (Fin n → Fin d → ℝ) → ℝ := fun x => F (asm x) with hf
  have hfm : Measurable f := hF.comp hasmm
  have hfrs : ∀ W, f (rs W) = F W := by
    intro W
    change F (asm (rs W)) = F W
    refine hdep _ _ fun e he => ?_
    obtain ⟨a, rfl⟩ := hedgeSet e he
    rw [hasm_ed]
    simp only [hrs, Equiv.symm_apply_apply, Prod.mk.eta]
  have hbd : BoundedDiff f c := by
    intro i x y hxy
    refine hbdd (idx.symm i).1 (idx.symm i).2 _ _ fun e he => ?_
    by_cases h : ∃ a : Ed d, a.ed = e
    · obtain ⟨a, rfl⟩ := h
      rw [hasm_ed, hasm_ed, hxy (idx a.1)]
      intro hc
      apply he
      have : a.1 = idx.symm i := by rw [← hc, Equiv.symm_apply_apply]
      rw [← this]
      exact Sym2.mem_mk_left _ _
    · rw [hasm0 _ _ h, hasm0 _ _ h]
  clear_value f rs
  have hIf : ∫ x, f x ∂(Measure.pi fun _ => ρ1) = ∫ W, F W ∂marks d := by
    have h := integral_map (μ := marks d) (φ := rs) hrsmp.measurable.aemeasurable (f := f)
      hfm.aestronglyMeasurable
    rw [hrsmp.map_eq] at h
    rw [h]
    simp only [hfrs]
  have hmc := mcdiarmid (fun _ : Fin n => ρ1) f hfm c hc hn0 hbd a ha
  rw [hIf] at hmc
  set Bad : Set (Fin n → Fin d → ℝ) := {x | a ≤ f x - ∫ W, F W ∂marks d} with hBad
  have hBm : MeasurableSet Bad := measurableSet_le measurable_const (hfm.sub_const _)
  have hpre : {Y | a ≤ F Y - ∫ W, F W ∂marks d} = rs ⁻¹' Bad := by
    ext Y
    simp only [hBad, Set.mem_preimage, Set.mem_ofPred_eq, hfrs]
  rw [hpre, measureReal_def, hrsmp.measure_preimage hBm.nullMeasurableSet, ← measureReal_def]
  refine hmc.trans (le_of_eq ?_)
  rw [hncard]

end HyperTours
