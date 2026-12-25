module

public import HyperTours.Named
public import HyperTours.Lower

/-!
# Theorem 1 from `FreshCovers` and `TourJoin` (article, Section 9)

The argument for unbounded costs is that of `Tours.of_capped`, on the cube.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace HyperTours

open Tours

variable {s : ℝ} {ρ μ : Measure ℝ}

lemma scale_nonneg (s : ℝ) (n : ℕ) : 0 ≤ scale s n :=
  div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)

lemma mp_capped (hρ : IsCostLaw s ρ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    MeasurePreserving (fun (z : Sym2 (Cube n) → ℝ) e => min (z e) t) (cubeCosts n ρ)
      (cubeCosts n (capped t ρ)) := by
  have := hρ.prob
  have := (isCostLaw_capped hρ ht).prob
  exact measurePreserving_pi _ _ fun _ => ⟨measurable_cap t, rfl⟩

/-- The bounded case, on the original costs. -/
lemma tendsto_capped (hρ : IsCostLaw s ρ) {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} {β : ℝ}
    {D : ∀ n, (Sym2 (Cube n) → ℝ) → ℝ} (hD : ∀ n, Measurable (D n))
    (h : Tendsto (fun n : ℕ => eLpNorm (fun z => scale s n * D n z - β) p
      (cubeCosts n (capped t ρ))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => eLpNorm (fun z => scale s n * D n (fun e => min (z e) t) - β) p
      (cubeCosts n ρ)) atTop (𝓝 0) := by
  refine h.congr fun n => ?_
  exact (eLpNorm_comp_measurePreserving (((hD n).const_mul _).sub_const β).aestronglyMeasurable
    (mp_capped hρ ht n)).symm

lemma of_capped (hρ : IsCostLaw s ρ) (h2 : ρ (Set.Ici 2) ≠ 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) (hm : MemLp id p ρ) {β : ℝ}
    (Pr : ∀ n, Finset (Sym2 (Cube n)) → Prop) (hPr : ∀ n, 2 ≤ n → ∃ M, Pr n M)
    (hA : Tendsto (fun n : ℕ => eLpNorm (fun z => scale s n *
      leastCost (Pr n) (fun e => min (z e) 2) - β) p (cubeCosts n ρ)) atTop (𝓝 0))
    (hB : Tendsto (fun n : ℕ => eLpNorm (fun z => scale s n *
      leastCost (Pr n) (fun e => min (z e) 1) - β) p (cubeCosts n ρ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => eLpNorm (fun z => scale s n * leastCost (Pr n) z - β) p
      (cubeCosts n ρ)) atTop (𝓝 0) := by
  have := hρ.prob
  set ν : Measure ℝ := ρ[|Set.Ici 2] with hν
  have hνp : IsProbabilityMeasure ν := cond_isProbabilityMeasure h2
  set K : ℝ≥0∞ := eLpNorm (fun v : ℝ => v - 2) p ν with hK
  have hKtop : K ≠ ⊤ := by
    have h3 : MemLp id p ν := by
      rw [hν]
      exact (hm.restrict (Set.Ici 2)).smul_measure (ENNReal.inv_ne_top.2 h2)
    exact (h3.sub (memLp_const (2:ℝ))).eLpNorm_lt_top.ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- the coupling
  set g : ℝ × ℝ → ℝ := fun q => if q.1 < 2 then q.1 else q.2 with hg
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_fst measurable_snd
  have hmg : MeasurePreserving g (ρ.prod ν) ρ := by
    refine ⟨hgm, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply hgm hS]
    have e1 : g ⁻¹' S = ((S ∩ Set.Iio 2) ×ˢ Set.univ) ∪ (Set.Ici 2 ×ˢ S) := by
      ext ⟨u, v⟩
      by_cases h : u < 2
      · simp [hg, h, not_le.2 h]
      · simp [hg, h, not_lt.1 h]
    have hd : Disjoint ((S ∩ Set.Iio (2:ℝ)) ×ˢ (Set.univ : Set ℝ)) (Set.Ici 2 ×ˢ S) := by
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨⟨-, h⟩, -⟩ ⟨h', -⟩
      exact absurd (show u < 2 from h) (not_lt.2 h')
    rw [e1, measure_union hd (measurableSet_Ici.prod hS), Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, hν, cond_apply measurableSet_Ici, ← mul_assoc,
      ENNReal.mul_inv_cancel h2 (measure_ne_top _ _), one_mul]
    have e2 : S ∩ Set.Iio 2 = S \ Set.Ici 2 := by ext x; simp
    rw [e2, Set.inter_comm (Set.Ici 2), add_comm]
    exact measure_inter_add_diff S measurableSet_Ici
  have hmp : ∀ n : ℕ, MeasurePreserving
      (fun (x : (Sym2 (Cube n) → ℝ) × (Sym2 (Cube n) → ℝ)) e => g (x.1 e, x.2 e))
      ((cubeCosts n ρ).prod (cubeCosts n ν)) (cubeCosts n ρ) := by
    intro n
    have a := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Sym2 (Cube n)) (fun _ => ρ)
      (fun _ => ν)).symm
    have b : MeasurePreserving (fun (y : Sym2 (Cube n) → ℝ × ℝ) e => g (y e))
        (Measure.pi fun _ => ρ.prod ν) (cubeCosts n ρ) := measurePreserving_pi _ _ fun _ => hmg
    exact b.comp a
  -- the excess
  have hmain : ∀ n : ℕ, 2 ≤ n →
      eLpNorm (fun z => leastCost (Pr n) z - leastCost (Pr n) (fun e => min (z e) 2)) p (cubeCosts n ρ)
      ≤ K * eLpNorm (fun z => leastCost (Pr n) (fun e => min (z e) 2)
          - leastCost (Pr n) (fun e => min (z e) 1)) p (cubeCosts n ρ) := by
    intro n hn
    set D : (Sym2 (Cube n) → ℝ) → ℝ := leastCost (Pr n) with hD
    have hDm : Measurable D := measurable_leastCost
    have hcm : ∀ t : ℝ, Measurable fun z : Sym2 (Cube n) → ℝ => D (fun e => min (z e) t) :=
      fun t => hDm.comp (measurable_pi_iff.2 fun e => (measurable_pi_apply e).min measurable_const)
    set Δ : (Sym2 (Cube n) → ℝ) → ℝ := fun z => D z - D (fun e => min (z e) 2) with hΔ
    have hΔm : Measurable Δ := hDm.sub (hcm 2)
    set E : (Sym2 (Cube n) → ℝ) → ℝ :=
      fun z => D (fun e => min (z e) 2) - D (fun e => min (z e) 1) with hE
    have hEm : Measurable E := (hcm 2).sub (hcm 1)
    have hνn : IsProbabilityMeasure (cubeCosts n ν) := by infer_instance
    have hVm : ∀ e : Sym2 (Cube n), MeasurePreserving (fun V : Sym2 (Cube n) → ℝ => V e)
        (cubeCosts n ν) ν := fun e => measurePreserving_eval (fun _ : Sym2 (Cube n) => ν) e
    have hV2 : ∀ᵐ V ∂cubeCosts n ν, ∀ e, 2 ≤ V e := by
      have h3 : ∀ᵐ v ∂ν, (2:ℝ) ≤ v := by rw [hν]; exact ae_cond_mem measurableSet_Ici
      exact ae_all_iff.2 fun e => (hVm e).quasiMeasurePreserving.ae h3
    set H := fun (x : (Sym2 (Cube n) → ℝ) × (Sym2 (Cube n) → ℝ)) e => g (x.1 e, x.2 e) with hH
    have hΔH : eLpNorm Δ p (cubeCosts n ρ) = eLpNorm (Δ ∘ H) p ((cubeCosts n ρ).prod (cubeCosts n ν)) :=
      (eLpNorm_comp_measurePreserving hΔm.aestronglyMeasurable (hmp n)).symm
    have hinner : ∀ U : Sym2 (Cube n) → ℝ,
        ∫⁻ V, ‖Δ (H (U, V))‖ₑ ^ p.toReal ∂cubeCosts n ν ≤ (K * ‖E U‖ₑ) ^ p.toReal := by
      intro U
      obtain ⟨M, hM, he⟩ := exists_leastCost (hPr n hn) (fun e => min (U e) 2)
      rw [← hD] at he
      set S := M.filter fun e => 2 ≤ U e with hS
      -- the number of capped edges
      have hcard : (#S : ℝ) ≤ E U := by
        have h1 : D (fun e => min (U e) 1) ≤ ∑ e ∈ M, min (U e) 1 := leastCost_le hM
        have h3 : ∑ e ∈ M, min (U e) 1 ≤ ∑ e ∈ M, (min (U e) 2 - if 2 ≤ U e then 1 else 0) := by
          refine sum_le_sum fun e _ => ?_
          split_ifs with h
          · rw [min_eq_right h, min_eq_right (by linarith : (1:ℝ) ≤ U e)]; norm_num
          · rw [sub_zero]; exact min_le_min_left _ (by norm_num)
        rw [sum_sub_distrib, sum_boole, ← hS] at h3
        simp only [hE]
        rw [he]; linarith
      set F : (Sym2 (Cube n) → ℝ) → ℝ := fun V => ∑ e ∈ S, (V e - 2) with hF
      have hFm : Measurable F := Finset.measurable_sum _ fun e _ =>
        (measurable_pi_apply e).sub_const _
      have hle : ∀ᵐ V ∂cubeCosts n ν, ‖Δ (H (U, V))‖ₑ ^ p.toReal ≤ ‖F V‖ₑ ^ p.toReal := by
        filter_upwards [hV2] with V hV
        refine ENNReal.rpow_le_rpow ?_ hr0.le
        have hcap : (fun e => min (H (U, V) e) 2) = fun e => min (U e) 2 := by
          funext e
          simp only [hH, hg]
          split_ifs with h
          · rfl
          · rw [min_eq_right (hV e), min_eq_right (not_lt.1 h)]
        have hlow : D (fun e => min (U e) 2) ≤ D (H (U, V)) := by
          obtain ⟨M', hM', he'⟩ := exists_leastCost (hPr n hn) (H (U, V))
          rw [← hD] at he'
          rw [he', ← hcap]
          exact (leastCost_le hM').trans (sum_le_sum fun e _ => min_le_left _ _)
        have hup : D (H (U, V)) ≤ D (fun e => min (U e) 2) + F V := by
          have h1 : D (H (U, V)) ≤ ∑ e ∈ M, H (U, V) e := leastCost_le hM
          have h3 : ∑ e ∈ M, H (U, V) e
              = ∑ e ∈ M, (min (U e) 2 + if 2 ≤ U e then V e - 2 else 0) := by
            refine sum_congr rfl fun e _ => ?_
            simp only [hH, hg]
            by_cases h : U e < 2
            · rw [if_pos h, if_neg (not_le.2 h), add_zero, min_eq_left h.le]
            · rw [if_neg h, if_pos (not_lt.1 h), min_eq_right (not_lt.1 h)]; ring
          rw [h3, sum_add_distrib, ← sum_filter, ← hS, ← he] at h1
          exact h1
        have h0 : 0 ≤ Δ (H (U, V)) := by simp only [hΔ]; rw [hcap]; linarith
        have h4 : Δ (H (U, V)) ≤ F V := by simp only [hΔ]; rw [hcap]; linarith
        rw [Real.enorm_of_nonneg h0, Real.enorm_of_nonneg (h0.trans h4)]
        exact ENNReal.ofReal_le_ofReal h4
      have hFn : eLpNorm F p (cubeCosts n ν) ≤ K * ‖E U‖ₑ := by
        have h1 : F = ∑ e ∈ S, fun V : Sym2 (Cube n) → ℝ => V e - 2 := by
          funext V; simp [hF]
        have h3 : eLpNorm F p (cubeCosts n ν) ≤ ∑ e ∈ S, K := by
          rw [h1]
          refine (eLpNorm_sum_le hp1).trans (sum_le_sum fun e _ => le_of_eq ?_)
          exact eLpNorm_comp_measurePreserving
            (measurable_id.sub_const (2:ℝ)).aestronglyMeasurable (hVm e)
        refine h3.trans ?_
        rw [sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul' le_rfl ?_
        rw [Real.enorm_of_nonneg ((Nat.cast_nonneg _).trans hcard), ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard
      refine (lintegral_mono_ae hle).trans ?_
      have h5 := ENNReal.rpow_le_rpow hFn hr0.le
      rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hFm.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at h5
    have hΔHm : Measurable (Δ ∘ H) := hΔm.comp (hmp n).measurable
    rw [hΔH, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hΔHm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hEm.aestronglyMeasurable]
    have h6 : ∫⁻ x, ‖(Δ ∘ H) x‖ₑ ^ p.toReal ∂((cubeCosts n ρ).prod (cubeCosts n ν))
        ≤ K ^ p.toReal * ∫⁻ U, ‖E U‖ₑ ^ p.toReal ∂cubeCosts n ρ := by
      rw [lintegral_prod _ (hΔHm.enorm.pow_const _).aemeasurable,
        ← lintegral_const_mul _ (hEm.enorm.pow_const _)]
      refine lintegral_mono fun U => ?_
      refine (hinner U).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    refine (ENNReal.rpow_le_rpow h6 (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  -- conclusion
  have hcm : ∀ (n : ℕ) (t : ℝ), Measurable fun z : Sym2 (Cube n) → ℝ =>
      scale s n * leastCost (Pr n) (fun e => min (z e) t) - β := fun n t =>
    ((measurable_leastCost.comp (measurable_pi_iff.2 fun e =>
      (measurable_pi_apply e).min measurable_const)).const_mul _).sub_const _
  have h0 : Tendsto (fun n : ℕ => K * (eLpNorm (fun z => scale s n *
        leastCost (Pr n) (fun e => min (z e) 2) - β) p (cubeCosts n ρ)
      + eLpNorm (fun z => scale s n *
        leastCost (Pr n) (fun e => min (z e) 1) - β) p (cubeCosts n ρ))
      + eLpNorm (fun z => scale s n *
        leastCost (Pr n) (fun e => min (z e) 2) - β) p (cubeCosts n ρ)) atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul (a := K) (hA.add hB) (Or.inr hKtop)).add hA
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  set a : ℝ := scale s n with ha
  have ha0 : 0 ≤ a := scale_nonneg s n
  have e1 : (fun z : Sym2 (Cube n) → ℝ => a * leastCost (Pr n) z - β)
      = (a • fun z => leastCost (Pr n) z - leastCost (Pr n) (fun e => min (z e) 2))
        + fun z => a * leastCost (Pr n) (fun e => min (z e) 2) - β := by
    funext z; simp; ring
  rw [e1]
  refine (eLpNorm_add_le hp1).trans (add_le_add ?_ le_rfl)
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha0]
  refine (mul_le_mul' le_rfl (hmain n hn)).trans ?_
  rw [← mul_assoc, mul_comm (ENNReal.ofReal a) K, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← Real.enorm_of_nonneg ha0, ← eLpNorm_const_smul]
  have e2 : (a • fun z : Sym2 (Cube n) → ℝ => leastCost (Pr n) (fun e => min (z e) 2)
        - leastCost (Pr n) (fun e => min (z e) 1))
      = (fun z => a * leastCost (Pr n) (fun e => min (z e) 2) - β)
        - fun z => a * leastCost (Pr n) (fun e => min (z e) 1) - β := by
    funext z; simp; ring
  rw [e2]
  exact eLpNorm_sub_le hp1

/-! ## Convergence from the two one-sided bounds -/

/-- An upper bound on the `L^p` norms and a lower bound in probability, both sharp, give
convergence in `L^p`. -/
lemma tendsto_of_sandwich {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ} (hX : ∀ n, Measurable (X n))
    (h0 : ∀ n, ∀ᵐ ω ∂P n, 0 ≤ X n ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {β : ℝ} (hβ : 0 < β)
    (hup : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, eLpNorm (X n) p (P n) ≤ ENNReal.ofReal (β + η))
    (hlow : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | X n ω < β - ε}) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun ω => X n ω - β) p (P n)) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hr0 : 0 < p.toReal := one_pos.trans_le hr1
  set m : ∀ n, Ω n → ℝ := fun n ω => min (X n ω) β with hm
  have hmm : ∀ n, Measurable (m n) := fun n => (hX n).min measurable_const
  have hmb : ∀ n, ∀ᵐ ω ∂P n, 0 ≤ m n ω ∧ m n ω ≤ β := fun n =>
    (h0 n).mono fun ω h => ⟨le_min h hβ.le, min_le_right _ _⟩
  -- the part below `β`
  have hA : Tendsto (fun n => eLpNorm (fun ω => m n ω - β) p (P n)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_moment (q := p + 1) (C := ENNReal.ofReal β)
      (fun n => (hmm n).sub_const β) (ENNReal.lt_add_right hp one_ne_zero) ENNReal.ofReal_ne_top
      (Eventually.of_forall fun n => ?_) (fun ε hε => ?_) hp1
    · have h1 : ∀ᵐ ω ∂P n, ‖m n ω - β‖ ≤ β := (hmb n).mono fun ω h => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2]
      refine (eLpNorm_le_of_ae_bound ((hmm n).sub_const β).aestronglyMeasurable h1).trans ?_
      rw [measure_univ, ENNReal.one_rpow, one_mul]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlow ε hε)
        (fun _ => zero_le) fun n => measure_mono fun ω (h : ε < |m n ω - β|) => ?_
      change X n ω < β - ε
      have h2 : m n ω - β ≤ 0 := sub_nonpos.2 (min_le_right _ _)
      rw [abs_of_nonpos h2] at h
      rcases min_cases (X n ω) β with ⟨e, -⟩ | ⟨e, -⟩
      · simp only [hm, e] at h; linarith
      · simp only [hm, e] at h; linarith
  -- the part above `β`
  have hsuper : ∀ n, eLpNorm (fun ω => X n ω - m n ω) p (P n) ^ p.toReal
      + eLpNorm (m n) p (P n) ^ p.toReal ≤ eLpNorm (X n) p (P n) ^ p.toReal := by
    intro n
    have e : ∀ f : Ω n → ℝ, Measurable f →
        eLpNorm f p (P n) ^ p.toReal = ∫⁻ ω, ‖f ω‖ₑ ^ p.toReal ∂P n := by
      intro f hf
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hf.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    have hsub : Measurable fun ω => X n ω - m n ω := (hX n).sub (hmm n)
    rw [e _ hsub, e _ (hmm n), e _ (hX n),
      ← lintegral_add_left (hsub.enorm.pow_const _)]
    refine lintegral_mono_ae ((h0 n).mono fun ω h => ?_)
    have h1 : 0 ≤ m n ω := le_min h hβ.le
    have h2 : 0 ≤ X n ω - m n ω := sub_nonneg.2 (min_le_left _ _)
    rw [Real.enorm_of_nonneg h, Real.enorm_of_nonneg h1, Real.enorm_of_nonneg h2]
    refine (ENNReal.add_rpow_le_rpow_add _ _ hr1).trans_eq ?_
    rw [← ENNReal.ofReal_add h2 h1, sub_add_cancel]
  have hB : Tendsto (fun n => eLpNorm (fun ω => X n ω - m n ω) p (P n)) atTop (𝓝 0) := by
    have key : Tendsto (fun n => eLpNorm (fun ω => X n ω - m n ω) p (P n) ^ p.toReal)
        atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro e he
      set b : ℝ≥0∞ := ENNReal.ofReal β ^ p.toReal with hb
      have hbtop : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top
      -- choose `η` so that the two sides are `e`-close
      have hc : Tendsto (fun η : ℝ => ENNReal.ofReal (β + η) ^ p.toReal) (𝓝[>] 0) (𝓝 b) := by
        have h1 : Tendsto (fun η : ℝ => β + η) (𝓝[>] 0) (𝓝 β) := by
          have : Tendsto (fun η : ℝ => β + η) (𝓝 0) (𝓝 (β + 0)) :=
            tendsto_const_nhds.add tendsto_id
          rw [add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact (ENNReal.tendsto_ofReal h1).ennrpow_const _
      have he2 : e / 2 ≠ 0 := (ENNReal.half_pos he.ne').ne'
      obtain ⟨η, hη1, hη2⟩ := ((hc.eventually (ge_mem_nhds
        (ENNReal.lt_add_right hbtop he2))).and self_mem_nhdsWithin).exists
      have hm1 : Tendsto (fun n => eLpNorm (m n) p (P n) ^ p.toReal) atTop (𝓝 b) := by
        refine Filter.Tendsto.ennrpow_const _ ?_
        have hcst : ∀ n, eLpNorm (fun _ : Ω n => β) p (P n) = ENNReal.ofReal β := fun n => by
          rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ,
            ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hβ.le]
        have hle : ∀ n, eLpNorm (m n) p (P n) ≤ ENNReal.ofReal β := fun n => by
          rw [← hcst n]
          refine eLpNorm_mono_ae (hmm n).aestronglyMeasurable ((hmb n).mono fun ω h => ?_)
          rw [Real.norm_of_nonneg h.1, Real.norm_of_nonneg hβ.le]; exact h.2
        have hge : ∀ n, ENNReal.ofReal β - eLpNorm (fun ω => m n ω - β) p (P n)
            ≤ eLpNorm (m n) p (P n) := fun n => by
          rw [tsub_le_iff_right, ← hcst n]
          have h1 : (fun _ : Ω n => β) = m n - fun ω => m n ω - β := by
            funext ω; simp
          rw [h1]
          exact eLpNorm_sub_le hp1
        have hl : Tendsto (fun n => ENNReal.ofReal β - eLpNorm (fun ω => m n ω - β) p (P n))
            atTop (𝓝 (ENNReal.ofReal β)) := by
          have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ENNReal.ofReal β)) hA
            (Or.inl ENNReal.ofReal_ne_top)
          simpa using this
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hge hle
      have hm2 : ∀ᶠ n in atTop, b ≤ eLpNorm (m n) p (P n) ^ p.toReal + e / 2 := by
        by_cases hbe : b ≤ e / 2
        · exact Eventually.of_forall fun n => hbe.trans le_add_self
        have hb0 : b ≠ 0 := fun h => hbe (h ▸ zero_le)
        filter_upwards [hm1.eventually (lt_mem_nhds
          (ENNReal.sub_lt_self hbtop hb0 he2))] with n hn
        exact tsub_le_iff_right.1 hn.le
      filter_upwards [hup η hη2, hm2] with n h1 h2
      have h3 := (hsuper n).trans ((ENNReal.rpow_le_rpow h1 hr0.le).trans hη1)
      have h4 : eLpNorm (fun ω => X n ω - m n ω) p (P n) ^ p.toReal
          + eLpNorm (m n) p (P n) ^ p.toReal
          ≤ e + eLpNorm (m n) p (P n) ^ p.toReal := by
        refine h3.trans ((add_le_add h2 le_rfl).trans_eq ?_)
        rw [add_assoc, ENNReal.add_halves, add_comm]
      refine (ENNReal.add_le_add_iff_right ?_).1 h4
      refine ENNReal.rpow_ne_top_of_nonneg hr0.le
        (ne_top_of_le_ne_top (b := ENNReal.ofReal β) ENNReal.ofReal_ne_top ?_)
      have : eLpNorm (fun _ : Ω n => β) p (P n) = ENNReal.ofReal β := by
        rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ,
          ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hβ.le]
      rw [← this]
      refine eLpNorm_mono_ae (hmm n).aestronglyMeasurable ((hmb n).mono fun ω h => ?_)
      rw [Real.norm_of_nonneg h.1, Real.norm_of_nonneg hβ.le]; exact h.2
    have := key.ennrpow_const (1 / p.toReal)
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hr0)] at this
    refine this.congr fun n => ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  have hsum := hB.add hA
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  have h1 : (fun ω => X n ω - β) = (fun ω => X n ω - m n ω) + fun ω => m n ω - β := by
    funext ω; simp
  rw [h1]
  exact eLpNorm_add_le hp1

/-! ## The upper bound for bounded costs -/

/-- The assembled tour, for one value of `D` and `q`. -/
lemma upper_step (hρ : IsCostLaw s ρ) {Z : ℝ} (hZ : ρ (Set.Ioi Z) = 0) (hZ0 : 0 ≤ Z)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hJ : TourJoin) {D q : ℕ} (hD : 1 ≤ D) (hq : 1 ≤ q) {A B : ℝ}
    (𝒬 : Finset (Sym2 (Cube D))) (h𝒬 : (#𝒬 : ℝ) ≤ B) (hcov : ∃ P, IsPathCover (Q D) P 𝒬)
    (hA0 : 0 ≤ A)
    (hA : eLpNorm (fun z => scale s D * coverCost (Q D) 𝒬 z) p (cubeCosts D ρ)
      ≤ ENNReal.ofReal A) :
    eLpNorm (fun z => scale s (D + (2 + q)) * tourCost (D + (2 + q)) z) p
        (cubeCosts (D + (2 + q)) ρ)
      ≤ ENNReal.ofReal ((((D + (2 + q) : ℕ) : ℝ) / D) ^ (1 / s) * A
        + scale s (D + (2 + q)) * Z * (4 * 2 ^ D + 4 * 2 ^ q * B)) := by
  have := hρ.prob
  set n := D + (2 + q) with hn
  obtain ⟨ord, -, h⟩ := hJ D q hD hq
  obtain ⟨E, hE, hT⟩ := h 𝒬 hcov
  set lift : Fin (copies q) → (Sym2 (Cube n) → ℝ) → Sym2 (Cube D) → ℝ :=
    fun k z e => z (Sym2.map (inCopy (ord k)) e) with hlift
  have hinj : ∀ c : Cube (2 + q), Function.Injective (inCopy (D := D) c) := by
    intro c x y hxy
    funext i
    have := congrFun hxy (Fin.castAdd (2 + q) i)
    simpa [inCopy, Fin.append_left] using this
  have hmp : ∀ k, MeasurePreserving (lift k) (cubeCosts n ρ) (cubeCosts D ρ) := fun k =>
    mp_inj ρ (Sym2.map.injective (hinj (ord k)))
  set a := scale s n with ha
  have ha0 : 0 ≤ a := scale_nonneg s n
  set F : Fin (copies q) → (Sym2 (Cube n) → ℝ) → ℝ :=
    fun k z => a * coverCost (Q D) 𝒬 (lift k z) with hF
  have hFm : ∀ k, Measurable (F k) := fun k =>
    (measurable_leastCost.comp (hmp k).measurable).const_mul _
  set c₀ : ℝ := a * Z * (4 * 2 ^ D + 4 * 2 ^ q * B) with hc₀
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans h𝒬
  have hc0 : 0 ≤ c₀ := mul_nonneg (mul_nonneg ha0 hZ0) (by positivity)
  -- pointwise bound
  have hZae : ∀ᵐ z ∂cubeCosts n ρ, ∀ e, z e ≤ Z := by
    have h1 : ∀ᵐ x ∂ρ, x ≤ Z := by
      rw [ae_iff]; simpa only [not_le, Set.Ioi] using hZ
    exact ae_all_iff.2 fun e => (measurePreserving_eval (fun _ : Sym2 (Cube n) => ρ)
      e).quasiMeasurePreserving.ae h1
  have hcop : copies q + 1 ≤ 4 * 2 ^ q := by
    unfold copies; have := Nat.one_le_two_pow (n := q); omega
  have hEr : (#E : ℝ) ≤ 4 * 2 ^ D + 4 * 2 ^ q * B := by
    have h1 : (#E : ℝ) ≤ 4 * 2 ^ D + ((copies q : ℝ) + 1) * #𝒬 := by exact_mod_cast hE
    have h2 : ((copies q : ℝ) + 1) ≤ 4 * 2 ^ q := by exact_mod_cast hcop
    exact h1.trans (by gcongr)
  have hpt : ∀ᵐ z ∂cubeCosts n ρ, ‖a * tourCost n z‖ ≤ (∑ k, F k z) + c₀ := by
    filter_upwards [cubeCosts_ae_nonneg hρ n, hZae] with z hz hzZ
    have hP : ∀ k, ∃ P, IsPathCover (Q D) P 𝒬 ∧
        coverCost (Q D) 𝒬 (lift k z) = ∑ e ∈ P, lift k z e := fun k =>
      exists_leastCost hcov (lift k z)
    choose P hP hPc using hP
    obtain ⟨T, hTt, hsub⟩ := hT P hP
    have h1 : tourCost n z ≤ ∑ e ∈ T, z e := leastCost_le hTt
    have hunion : ∀ (S : Finset (Fin (copies q))) (f : Fin (copies q) → Finset (Sym2 (Cube n))),
        ∑ e ∈ S.biUnion f, z e ≤ ∑ k ∈ S, ∑ e ∈ f k, z e := by
      intro S f
      induction S using Finset.induction with
      | empty => simp
      | insert k S hk ih =>
        rw [biUnion_insert, sum_insert hk]
        have h2 := sum_union_inter (s₁ := f k) (s₂ := S.biUnion f) (f := z)
        have h3 : 0 ≤ ∑ e ∈ f k ∩ S.biUnion f, z e := sum_nonneg fun e _ => hz e
        linarith
    have h2 : ∑ e ∈ T, z e ≤ (∑ e ∈ E, z e)
        + ∑ k, ∑ e ∈ (P k).image (Sym2.map (inCopy (ord k))), z e := by
      refine (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hz e).trans ?_
      have h3 := sum_union_inter (s₁ := E)
        (s₂ := univ.biUnion fun k => (P k).image (Sym2.map (inCopy (ord k)))) (f := z)
      have h4 : 0 ≤ ∑ e ∈ E ∩ univ.biUnion (fun k => (P k).image (Sym2.map (inCopy (ord k)))),
          z e := sum_nonneg fun e _ => hz e
      have h5 := hunion univ fun k => (P k).image (Sym2.map (inCopy (ord k)))
      linarith
    have h3 : ∀ k, ∑ e ∈ (P k).image (Sym2.map (inCopy (ord k))), z e
        = coverCost (Q D) 𝒬 (lift k z) := fun k => by
      rw [hPc k, sum_image fun x _ y _ hxy => Sym2.map.injective (hinj (ord k)) hxy]
    have h4 : ∑ e ∈ E, z e ≤ Z * (4 * 2 ^ D + 4 * 2 ^ q * B) := by
      refine (sum_le_card_nsmul E z Z fun e _ => hzZ e).trans ?_
      rw [nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hEr hZ0
    rw [sum_congr rfl fun k _ => h3 k] at h2
    have h0 : 0 ≤ tourCost n z := leastCost_nonneg hz
    rw [Real.norm_of_nonneg (mul_nonneg ha0 h0)]
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (h2.trans (add_le_add h4 le_rfl))) ha0
    refine h5.trans_eq ?_
    simp only [hF, hc₀, ← mul_sum]
    ring
  have htm : Measurable fun z => a * tourCost n z := measurable_leastCost.const_mul _
  refine (eLpNorm_mono_ae_real htm.aestronglyMeasurable hpt).trans ?_
  have hsplit : (fun z => (∑ k, F k z) + c₀) = (∑ k, F k) + fun _ => c₀ := by
    funext z; simp
  rw [hsplit]
  refine (eLpNorm_add_le hp1).trans ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hcst : eLpNorm (fun _ => c₀) p (cubeCosts n ρ) = ENNReal.ofReal c₀ := by
    rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hc0]
  have hone : ∀ k, eLpNorm (F k) p (cubeCosts n ρ)
      ≤ ENNReal.ofReal (a / scale s D * A) := by
    intro k
    have hsD : 0 < scale s D := by
      unfold scale
      have : (0:ℝ) < D := by exact_mod_cast hD
      positivity
    have e1 : F k = (a / scale s D) •
        ((fun w => scale s D * coverCost (Q D) 𝒬 w) ∘ lift k) := by
      funext z
      simp only [hF, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      field_simp
    have hm : Measurable fun w : Sym2 (Cube D) → ℝ => scale s D * coverCost (Q D) 𝒬 w :=
      measurable_leastCost.const_mul _
    rw [e1, eLpNorm_const_smul, eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (hmp k),
      Real.enorm_of_nonneg (div_nonneg ha0 hsD.le),
      ENNReal.ofReal_mul (div_nonneg ha0 hsD.le)]
    exact mul_le_mul' le_rfl hA
  have hsum : eLpNorm (∑ k, F k) p (cubeCosts n ρ)
      ≤ ENNReal.ofReal ((((n : ℕ) : ℝ) / D) ^ (1 / s) * A) := by
    refine (eLpNorm_sum_le hp1).trans ((sum_le_sum fun k _ => hone k).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hD0 : (0:ℝ) < D := by exact_mod_cast hD
    have hr : a / scale s D = ((n:ℝ) / D) ^ (1 / s) * (2 ^ D / 2 ^ n) := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hD0.le]
      simp only [ha, scale]
      have : (0:ℝ) < (D:ℝ) ^ (1/s) := Real.rpow_pos_of_pos hD0 _
      field_simp
    have hcnt : (copies q : ℝ) * (2 ^ D / 2 ^ n) ≤ 1 := by
      have h1 : copies q * 2 ^ D ≤ 2 ^ n := by
        have h2 : copies q ≤ 2 ^ (2 + q) := by
          rw [pow_add]; unfold copies; norm_num
        rw [hn, pow_add, mul_comm (2 ^ D)]
        exact Nat.mul_le_mul_right _ h2
      rw [mul_div_assoc', div_le_one (by positivity)]
      exact_mod_cast h1
    rw [hr]
    have hx : 0 ≤ ((n:ℝ) / D) ^ (1 / s) := Real.rpow_nonneg (by positivity) _
    calc (copies q : ℝ) * (((n:ℝ) / D) ^ (1 / s) * (2 ^ D / 2 ^ n) * A)
        = ((copies q : ℝ) * (2 ^ D / 2 ^ n)) * (((n:ℝ) / D) ^ (1 / s) * A) := by ring
      _ ≤ 1 * (((n:ℝ) / D) ^ (1 / s) * A) := by
          exact mul_le_mul_of_nonneg_right hcnt (mul_nonneg hx hA0)
      _ = _ := one_mul _
  rw [hcst]
  refine (add_le_add hsum le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (by positivity) _) hA0) hc0]

/-- The number of extra directions. -/
noncomputable def qOf (s : ℝ) (n : ℕ) : ℕ := Nat.clog 2 ⌈(n:ℝ) ^ (3 + 1/s)⌉₊

lemma qOf_spec (hs : 0 < s) {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ) ^ (3 + 1/s) ≤ 2 ^ qOf s n ∧ 1 ≤ qOf s n ∧ (2:ℝ) ^ qOf s n ≤ 4 * (n:ℝ) ^ (3 + 1/s) := by
  set x : ℝ := (n:ℝ) ^ (3 + 1/s) with hx
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have he : (0:ℝ) < 3 + 1/s := by positivity
  have hx1 : 1 < x := Real.one_lt_rpow hn1 he
  have hc : 1 < ⌈x⌉₊ := by rw [Nat.lt_ceil]; simpa using hx1
  have h1 : ⌈x⌉₊ ≤ 2 ^ qOf s n := Nat.le_pow_clog one_lt_two _
  have h2 : 2 ^ (qOf s n - 1) < ⌈x⌉₊ := by
    have hq : qOf s n = Nat.clog 2 ⌈x⌉₊ := rfl
    rw [hq, ← Nat.pred_eq_sub_one]
    exact Nat.pow_pred_clog_lt_self 2 hc
  have h3 : 1 ≤ qOf s n := Nat.clog_pos one_lt_two hc
  refine ⟨(Nat.le_ceil x).trans (by exact_mod_cast h1), h3, ?_⟩
  have h4 : (2:ℕ) ^ qOf s n ≤ 2 * ⌈x⌉₊ := by
    have : qOf s n = qOf s n - 1 + 1 := by omega
    rw [this, pow_succ]; omega
  have h5 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h6 : (2:ℝ) ^ qOf s n ≤ 2 * (⌈x⌉₊ : ℝ) := by exact_mod_cast h4
  linarith

lemma tendsto_qOf_div (hs : 0 < s) : Tendsto (fun n : ℕ => ((2 + qOf s n : ℕ):ℝ) / n)
    atTop (𝓝 0) := by
  set K : ℝ := (3 + 1/s) / Real.log 2 with hK
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using this
  have hb : Tendsto (fun n : ℕ => 4 / (n:ℝ) + K * (Real.log n / n)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).add (hlog.const_mul K)
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := (qOf_spec hs hn).2.2
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn0 _).ne',
    Real.log_rpow hn0, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h1
  have h2 : (qOf s n : ℝ) ≤ 2 + K * Real.log n := by
    rw [hK, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hl2]
    push_cast at h1
    nlinarith
  rw [mul_div_assoc', ← add_div]
  gcongr
  push_cast
  linarith

/-- The upper bound for bounded costs. -/
theorem upper_bounded (hF : FreshCovers) (hJ : TourJoin) (hs : 0 < s) (hρ : IsCostLaw s ρ)
    {Z : ℝ} (hZ : ρ (Set.Ioi Z) = 0) (hZ0 : 0 ≤ Z) (hμ : IsSolution 2 s μ) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, eLpNorm (fun z => scale s n * tourCost n z) p (cubeCosts n ρ)
      ≤ ENNReal.ofReal (beta s μ + η) := by
  have hβ := beta_pos (r := 2) (by norm_num) hs hμ
  set β := beta s μ with hβd
  -- choose `ε`
  obtain ⟨ε, hε, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) * (β + 2 * ε) + ε < β + η / 2 := by
    have hc : Tendsto (fun ε : ℝ => (1 + ε) * (β + 2 * ε) + ε) (𝓝[>] 0) (𝓝 β) := by
      have h0 : Continuous fun ε : ℝ => (1 + ε) * (β + 2 * ε) + ε := by fun_prop
      have := h0.tendsto 0
      simp only [add_zero, mul_zero, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := ((hc.eventually (gt_mem_nhds (show β < β + η/2 by linarith))).and
      self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  set A : ℝ := (1 + ε) * (β + 2 * ε) + ε with hAd
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨τ, C, hτ1, hτs, hC, hev⟩ := hF s p ρ μ Z hs hp1 hp hρ hZ hμ ε hε
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 hev
  -- the error term
  set err : ℕ → ℝ := fun n => (1 - ((2 + qOf s n : ℕ):ℝ) / n)⁻¹ ^ (1 / s) * A
    + (4 * Z * (n:ℝ) ^ (-(3:ℝ)) + Z * C * 2 ^ τ * (n:ℝ) ^ (-(τ - 1/s))) with herr
  have hlim : Tendsto err atTop (𝓝 A) := by
    have h1 : Tendsto (fun n : ℕ => (1 - ((2 + qOf s n : ℕ):ℝ) / n)⁻¹ ^ (1 / s)) atTop
        (𝓝 1) := by
      have h2 := ((tendsto_qOf_div hs).const_sub 1).inv₀ (by norm_num)
      have h3 := h2.rpow_const (p := 1/s) (Or.inl (by norm_num))
      simpa using h3
    have h4 : Tendsto (fun n : ℕ => (n:ℝ) ^ (-(3:ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h5 : Tendsto (fun n : ℕ => (n:ℝ) ^ (-(τ - 1/s))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.2 hτs)).comp tendsto_natCast_atTop_atTop
    have := (h1.mul_const A).add ((h4.const_mul (4 * Z)).add (h5.const_mul (Z * C * 2 ^ τ)))
    simpa [herr] using this
  filter_upwards [hlim.eventually (gt_mem_nhds (show A < β + η by linarith)),
    (tendsto_qOf_div hs).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    eventually_ge_atTop (max (2 * D₀ + 2) 2)] with n herr' hsmall hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hq1, hq2, -⟩ := qOf_spec hs hn2
  set q := qOf s n with hq
  rw [div_lt_iff₀ hn0] at hsmall
  have h2q : 2 * (2 + q) < n := by
    have : (2 * (2 + q) : ℝ) < n := by push_cast at hsmall ⊢; linarith
    exact_mod_cast this
  obtain ⟨D, hD⟩ : ∃ D, n = D + (2 + q) := ⟨n - (2 + q), by omega⟩
  have hD1 : 1 ≤ D := by omega
  have hDD : D₀ ≤ D := by have := le_trans (le_max_left _ _) hn; omega
  obtain ⟨𝒬, h𝒬, hcov, hnorm⟩ := hD₀ D hDD
  have h := upper_step hρ hZ hZ0 hp1 hJ hD1 hq2 𝒬 h𝒬 hcov hA0 hnorm
  rw [← hD] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ herr'.le))
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD1
  have hDr : (n:ℝ) = D + ((2 + q : ℕ):ℝ) := by exact_mod_cast hD
  have hratio : (n:ℝ) / D = (1 - ((2 + q : ℕ):ℝ) / n)⁻¹ := by
    have h1 : 1 - ((2 + q : ℕ):ℝ) / n = D / n := by
      rw [eq_div_iff hn0.ne', sub_mul, one_mul, div_mul_cancel₀ _ hn0.ne']
      linarith
    rw [h1, inv_div]
  rw [hratio]
  refine add_le_add le_rfl ?_
  have hsc : scale s n = (n:ℝ) ^ (1/s) / (4 * 2 ^ D * 2 ^ q) := by
    unfold scale
    congr 1
    conv_lhs => rw [hD, pow_add, pow_add]
    ring
  have hsplit : scale s n * Z * (4 * 2 ^ D + 4 * 2 ^ q * (C * 2 ^ D * (D:ℝ) ^ (-τ)))
      = Z * ((n:ℝ) ^ (1/s) / 2 ^ q) + Z * C * ((n:ℝ) ^ (1/s) * (D:ℝ) ^ (-τ)) := by
    rw [hsc]; field_simp
  rw [hsplit]
  refine add_le_add ?_ ?_
  · have h1 : (n:ℝ) ^ (1/s) / 2 ^ q ≤ (n:ℝ) ^ (-(3:ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : (n:ℝ) ^ (1/s) = (n:ℝ) ^ (-(3:ℝ)) * (n:ℝ) ^ (3 + 1/s) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left hq1 (Real.rpow_nonneg hn0.le _)
    refine (mul_le_mul_of_nonneg_left h1 hZ0).trans ?_
    have h3 : 0 ≤ Z * (n:ℝ) ^ (-(3:ℝ)) := mul_nonneg hZ0 (Real.rpow_nonneg hn0.le _)
    nlinarith
  · have h1 : (D:ℝ) ^ (-τ) ≤ 2 ^ τ * (n:ℝ) ^ (-τ) := by
      have h2 : (n:ℝ) / 2 ≤ D := by
        have : (2 * (2 + q : ℕ) : ℝ) < n := by exact_mod_cast h2q
        linarith
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)).trans_eq ?_
      rw [Real.div_rpow hn0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    have h3 : (n:ℝ) ^ (1/s) * (D:ℝ) ^ (-τ) ≤ 2 ^ τ * (n:ℝ) ^ (-(τ - 1/s)) := by
      refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn0.le _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add hn0]
      congr 2; ring
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hZ0 hC)).trans_eq ?_
    ring

/-- Theorem 1 for bounded costs. -/
theorem bounded_limit (hF : FreshCovers) (hJ : TourJoin) (hs : 0 < s) (hρ : IsCostLaw s ρ)
    {Z : ℝ} (hZ : ρ (Set.Ioi Z) = 0) (hμ : IsSolution 2 s μ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) :
    Tendsto (fun n : ℕ => eLpNorm (fun z => scale s n * tourCost n z - beta s μ) p
        (cubeCosts n ρ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun z => scale s n * factorCost n z - beta s μ) p
        (cubeCosts n ρ)) atTop (𝓝 0) := by
  have := hρ.prob
  have hβ := beta_pos (r := 2) (by norm_num) hs hμ
  have hZ' : ρ (Set.Ioi (max Z 0)) = 0 :=
    measure_mono_null (Set.Ioi_subset_Ioi (le_max_left _ _)) hZ
  have hup := fun η (hη : (0:ℝ) < η) =>
    upper_bounded hF hJ hs hρ hZ' (le_max_right _ _) hμ hp1 hp hη
  have hnonneg : ∀ (P : ∀ n, Finset (Sym2 (Cube n)) → Prop) (n : ℕ),
      ∀ᵐ z ∂cubeCosts n ρ, 0 ≤ scale s n * leastCost (P n) z := fun P n =>
    (cubeCosts_ae_nonneg hρ n).mono fun z hz =>
      mul_nonneg (scale_nonneg s n) (leastCost_nonneg hz)
  have hm : ∀ (P : ∀ n, Finset (Sym2 (Cube n)) → Prop) (n : ℕ),
      Measurable fun z => scale s n * leastCost (P n) z := fun P n =>
    measurable_leastCost.const_mul _
  have hle : ∀ n, 2 ≤ n → ∀ z : Sym2 (Cube n) → ℝ,
      scale s n * factorCost n z ≤ scale s n * tourCost n z := fun n hn z =>
    mul_le_mul_of_nonneg_left (factorCost_le_tourCost hn z) (scale_nonneg s n)
  constructor
  · refine tendsto_of_sandwich (hm fun n => IsTour (Q n)) (hnonneg fun n => IsTour (Q n)) hp1 hp
      hβ hup fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (lower_factor hs hρ hμ hε) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact measure_mono fun z (h : scale s n * tourCost n z < beta s μ - ε) =>
      (hle n hn z).trans_lt h
  · refine tendsto_of_sandwich (hm fun n => IsTwoFactor (Q n))
      (hnonneg fun n => IsTwoFactor (Q n)) hp1 hp hβ (fun η hη => ?_)
      (fun ε hε => lower_factor hs hρ hμ hε)
    filter_upwards [hup η hη, eventually_ge_atTop 2] with n h hn
    refine le_trans (eLpNorm_mono_ae (hm (fun n => IsTwoFactor (Q n)) n).aestronglyMeasurable
      ?_) h
    filter_upwards [hnonneg (fun n => IsTwoFactor (Q n)) n,
      hnonneg (fun n => IsTour (Q n)) n] with z h1 h2
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (show 0 ≤ scale s n * tourCost n z from h2)]
    exact hle n hn z

/-- **Theorem 1**, from Lemma 8.1 and Lemma 9.1 of the article. -/
theorem hypercubeLimit_of (hF : FreshCovers) (hJ : TourJoin) : HypercubeLimit := by
  intro s p ρ μ hs hp1 hp hρ hm hμ
  have := hρ.prob
  refine ⟨beta_pos (r := 2) (by norm_num) hs hμ, ?_⟩
  by_cases h2 : ρ (Set.Ici 2) = 0
  · exact bounded_limit hF hJ hs hρ (Z := 2)
      (measure_mono_null Set.Ioi_subset_Ici_self h2) hμ hp1 hp
  have hb : ∀ t : ℝ, 0 < t → _ := fun t ht =>
    bounded_limit hF hJ hs (isCostLaw_capped hρ ht) (capped_Ioi t ρ) hμ hp1 hp
  have hT : ∀ n : ℕ, Measurable (tourCost n) := fun _ => measurable_leastCost
  have hFm : ∀ n : ℕ, Measurable (factorCost n) := fun _ => measurable_leastCost
  exact ⟨of_capped hρ h2 hp1 hp hm (fun n => IsTour (Q n)) (fun _ h => exists_tour_cube h)
      (tendsto_capped hρ two_pos (D := tourCost) hT (hb 2 two_pos).1)
      (tendsto_capped hρ one_pos (D := tourCost) hT (hb 1 one_pos).1),
    of_capped hρ h2 hp1 hp hm (fun n => IsTwoFactor (Q n))
      (fun _ h => (exists_tour_cube h).imp fun _ h => IsTour.isTwoFactor h)
      (tendsto_capped hρ two_pos (D := factorCost) hFm (hb 2 two_pos).2)
      (tendsto_capped hρ one_pos (D := factorCost) hFm (hb 1 one_pos).2)⟩

end HyperTours
