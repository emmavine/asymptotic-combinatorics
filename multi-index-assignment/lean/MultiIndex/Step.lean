module

public import MultiIndex.Fragment

/-!
# One stage: fragmentation in a first field, the rest in an independent field

The two square roots add up: `√V = √b + v'`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace MultiIndex

variable {k n : ℕ}

/-- The union bound over the first field. -/
lemma prod_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X} {R : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {S : Set (X × Y)} (hS : MeasurableSet S)
    {A : Set X} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ᵐ x ∂P, x ∉ A → R.real (Prod.mk x ⁻¹' S) ≤ δ) :
    (P.prod R).real S ≤ δ + P.real A := by
  have h1 : (P.prod R) S ≤ ENNReal.ofReal δ + P A := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ x, R (Prod.mk x ⁻¹' S) ∂P
        ≤ ∫⁻ x, (ENNReal.ofReal δ + (toMeasurable P A).indicator 1 x) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [h] with x hx
          by_cases hA : x ∈ A
          · rw [Set.indicator_of_mem (subset_toMeasurable P A hA)]
            exact prob_le_one.trans (le_add_of_nonneg_left zero_le)
          · refine le_trans ?_ (le_add_of_nonneg_right zero_le)
            rw [← ENNReal.ofReal_toReal (measure_ne_top R (Prod.mk x ⁻¹' S))]
            exact ENNReal.ofReal_le_ofReal (hx hA)
      _ = ENNReal.ofReal δ + P A := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_one (measurableSet_toMeasurable P A), measure_toMeasurable]
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩) h1
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _), ENNReal.toReal_ofReal hδ] at h2

/-- The weights are optimal. -/
lemma weights {b v' : ℝ} (hb : 0 < b) (hv : 0 < v') :
    0 < √b / (√b + v') ∧ √b / (√b + v') < 1 ∧
      b / (√b / (√b + v')) + v' ^ 2 / (1 - √b / (√b + v')) = (√b + v') ^ 2 := by
  have hs : 0 < √b := Real.sqrt_pos.2 hb
  refine ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith), ?_⟩
  have h1 : 1 - √b / (√b + v') = v' / (√b + v') := by field_simp; ring
  rw [h1]
  nth_rewrite 1 [← Real.sq_sqrt hb.le]
  field_simp

theorem fragStep : FragStep := by
  classical
  intro k n r r' b γ η v' δ' hk hrn hb hγ hη hη1 hv' hS hgood G T hT hr hG
  have hf : (0:ℝ) < (n.factorial : ℝ) ^ (k - 1) := by positivity
  have hG0 : (0:ℝ) < #G := lt_of_lt_of_le (by positivity) hG
  have hGne : G.Nonempty := card_pos.1 (by exact_mod_cast hG0)
  -- all sets are enlarged to exactly `r` cells
  have hpad : ∀ σ, ∃ U : Finset (Cell k n), σ ∈ G → T σ ⊆ U ∧ U ⊆ cells σ ∧ #U = r := by
    intro σ
    by_cases hσ : σ ∈ G
    · obtain ⟨U, h1, h2, h3⟩ := exists_subsuperset_card_eq (hT σ hσ) (hr σ hσ)
        (by rw [card_cells]; exact hrn)
      exact ⟨U, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hσ⟩
  choose U hU using hpad
  have hS' : Real.exp (2 * b) * (n.factorial : ℝ) ^ (k - 1) * Sfrag k n r r' b
      ≤ η ^ 4 / 4 * #G := by
    calc Real.exp (2 * b) * (n.factorial : ℝ) ^ (k - 1) * Sfrag k n r r' b
        = (Real.exp (2 * b) / γ * Sfrag k n r r' b) * (γ * (n.factorial : ℝ) ^ (k - 1)) := by
          field_simp
      _ ≤ η ^ 4 / 4 * (γ * (n.factorial : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right hS (by positivity)
      _ ≤ η ^ 4 / 4 * #G := mul_le_mul_of_nonneg_left hG (by positivity)
  have hE := goodPart_prob hb hη hGne (fun σ hσ => (hU σ hσ).2.1) (fun σ hσ => (hU σ hσ).2.2) hS'
  obtain ⟨ha0, ha1, haV⟩ := weights hb hv'
  set a : ℝ := √b / (√b + v') with ha
  have ha1' : 0 < 1 - a := by linarith
  have hmp := mp_mn_pi (E := Cell k n) ha0 ha1
  set S : Set (Cell k n → ℝ) := {w | ∀ σ ∈ G, (√b + v') ^ 2 < ∑ e ∈ T σ, w e} with hSdef
  have hSm : MeasurableSet S := by
    have : S = ⋂ σ ∈ G, {w | (√b + v') ^ 2 < ∑ e ∈ T σ, w e} := by ext w; simp [hSdef]
    rw [this]
    exact Finset.measurableSet_biInter _ fun σ _ =>
      measurableSet_lt measurable_const (measurable_sum' _)
  have hpre := hmp.measure_preimage hSm.nullMeasurableSet
  have hreal : (costLaw k n).real S = ((expPi (Cell k n)).prod (expPi (Cell k n))).real
      ((fun (p : (Cell k n → ℝ) × (Cell k n → ℝ)) e => mn a (p.1 e, p.2 e)) ⁻¹' S) := by
    rw [measureReal_def, measureReal_def, hpre]; rfl
  -- the remaining sets
  have hsec : ∀ x : Cell k n → ℝ, (∀ e, 0 ≤ x e) →
      ¬ ((#(goodPart G U r' b x) : ℝ) < (1 - η) * #G) →
      (expPi (Cell k n)).real (Prod.mk x ⁻¹'
        ((fun (p : (Cell k n → ℝ) × (Cell k n → ℝ)) e => mn a (p.1 e, p.2 e)) ⁻¹' S)) ≤ δ' := by
    intro x hx hxE
    have hfr : ∀ σ, ∃ σ', σ ∈ goodPart G U r' b x → σ' ∈ G ∧ #(U σ' ∩ U σ) ≤ r' ∧
        ∑ e ∈ U σ' \ U σ, x e ≤ b := by
      intro σ
      by_cases hσ : σ ∈ goodPart G U r' b x
      · have h1 : x ∉ Bad G U r' b σ := by
          unfold goodPart at hσ; exact (mem_filter.1 hσ).2
        simp only [Bad, Set.mem_ofPred_eq, not_forall, not_lt] at h1
        obtain ⟨σ', h2, h3, h4⟩ := h1
        exact ⟨σ', fun _ => ⟨h2, h3, h4⟩⟩
      · exact ⟨σ, fun h => absurd h hσ⟩
    choose f hf' using hfr
    have hsubG : goodPart G U r' b x ⊆ G := by unfold goodPart; exact filter_subset _ _
    have hg := hgood (goodPart G U r' b x) (fun σ => U (f σ) ∩ U σ)
      (fun σ hσ => inter_subset_right.trans (hU σ (hsubG hσ)).2.1)
      (fun σ hσ => (hf' σ hσ).2.1) (by
        have := mul_le_mul_of_nonneg_left hG (show 0 ≤ 1 - η by linarith)
        have := not_lt.1 hxE
        nlinarith)
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hg
    filter_upwards [ae_nonneg (k := k) (n := n)] with y hy hyS σ hσ
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨h1, -, h3⟩ := hf' σ hσ
    have h4 : (√b + v') ^ 2 < ∑ e ∈ T (f σ), mn a (x e, y e) := hyS (f σ) h1
    have h5 : ∑ e ∈ T (f σ), mn a (x e, y e) ≤ ∑ e ∈ U (f σ), mn a (x e, y e) :=
      sum_le_sum_of_subset_of_nonneg (hU (f σ) h1).1 fun e _ _ =>
        le_min (div_nonneg (hx e) ha0.le) (div_nonneg (hy e) ha1'.le)
    have h6 : ∑ e ∈ U (f σ) ∩ U σ, mn a (x e, y e) ≤ v' ^ 2 / (1 - a) := by
      refine (sum_le_sum fun e _ => min_le_right _ _).trans ?_
      rw [← sum_div]
      exact div_le_div_of_nonneg_right hcon ha1'.le
    have h7 : ∑ e ∈ U (f σ) \ U σ, mn a (x e, y e) ≤ b / a := by
      refine (sum_le_sum fun e _ => min_le_left _ _).trans ?_
      rw [← sum_div]
      exact div_le_div_of_nonneg_right h3 ha0.le
    rw [← sum_inter_add_sum_sdiff (U (f σ)) (U σ)] at h5
    linarith
  have hδ : 0 ≤ δ' := by
    -- there is at least one admissible family
    obtain ⟨x, hx⟩ : ∃ x : Cell k n → ℝ, (∀ e, 0 ≤ x e) ∧
        ¬ ((#(goodPart G U r' b x) : ℝ) < (1 - η) * #G) := by
      by_contra hne
      have h1 : (1:ℝ) ≤ (costLaw k n).real {w | (#(goodPart G U r' b w) : ℝ) < (1 - η) * #G} := by
        refine (probReal_univ (μ := costLaw k n)).symm.le.trans ?_
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [ae_nonneg] with w hw _
        by_contra h2
        exact hne ⟨w, hw, h2⟩
      linarith
    exact measureReal_nonneg.trans (hsec x hx.1 hx.2)
  change (costLaw k n).real S ≤ δ' + η
  rw [hreal]
  refine (prod_bound (hmp.measurable hSm) hδ
    (A := {w | (#(goodPart G U r' b w) : ℝ) < (1 - η) * #G}) ?_).trans (add_le_add le_rfl hE)
  filter_upwards [ae_nonneg (k := k) (n := n)] with x hx hxE
  exact hsec x hx hxE

end MultiIndex
