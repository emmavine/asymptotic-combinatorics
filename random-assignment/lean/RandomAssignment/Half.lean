module

public import Mathlib

/-!
# Few constraints are active (Lemma 3.2 of the article)

`K` is a compact convex set of parameters of dimension at most `dim P`, `G` an affine map to
`ℝ^N`, and `w` a vector of independent exponential variables of mean one. The maximiser of a
strictly concave function `Φ` over `{p ∈ K | G p ≤ w}` cannot have a large positive part,
except with probability `2^(dim P) exp(-z/2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

namespace RandomAssignment

/-- Independent exponential variables of rate `r`. -/
noncomputable def expPi (N : ℕ) (r : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ => expMeasure r

lemma isProbabilityMeasure_expPi (N : ℕ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (expPi N r) := by
  have := isProbabilityMeasure_expMeasure hr
  unfold expPi
  infer_instance

lemma nullSingleton_expMeasure (r : ℝ) : NullSingletonClass (expMeasure r) := by
  refine ⟨fun x => ?_⟩
  unfold expMeasure gammaMeasure
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

lemma expMeasure_real_Ici {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (expMeasure r).real (Ici t) = exp (-(r * max t 0)) := by
  have := isProbabilityMeasure_expMeasure hr
  have := nullSingleton_expMeasure r
  have h1 : (expMeasure r).real (Ici t) = 1 - cdf (expMeasure r) t := by
    rw [cdf_eq_real, ← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ]
  rw [h1, cdf_expMeasure_eq hr]
  split_ifs with h
  · rw [max_eq_left h]; ring
  · rw [max_eq_right (le_of_not_ge h)]; simp

/-- The minimum of two independent `Exp(1/2)` variables is `Exp(1)`. -/
lemma map_min_exp :
    ((expMeasure (1/2)).prod (expMeasure (1/2))).map (fun y => min y.1 y.2) = expMeasure 1 := by
  have h2 := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1/2 by norm_num)
  have h1 := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  have hm : Measurable fun y : ℝ × ℝ => min y.1 y.2 := by fun_prop
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Ici]
  have hpre : (fun y : ℝ × ℝ => min y.1 y.2) ⁻¹' Ici t = Ici t ×ˢ Ici t := by
    ext ⟨a, b⟩; simp [le_min_iff, Prod.mk_le_mk]
  rw [hpre, Measure.prod_prod, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_mul]
  change (expMeasure (1/2)).real (Ici t) * (expMeasure (1/2)).real (Ici t)
    = (expMeasure 1).real (Ici t)
  rw [expMeasure_real_Ici (by norm_num), expMeasure_real_Ici one_pos, ← Real.exp_add]
  congr 1; ring

lemma pi_absolutelyContinuous_volume : ∀ (N : ℕ) (μ : Fin N → Measure ℝ)
    [∀ i, SigmaFinite (μ i)], (∀ i, μ i ≪ volume) → Measure.pi μ ≪ volume := by
  intro N
  induction N with
  | zero =>
    intro μ _ _
    rw [volume_pi, Subsingleton.elim μ fun _ => volume]
  | succ N ih =>
    intro μ _ h
    have h1 := (measurePreserving_piFinSuccAbove μ 0).symm _
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (N+1) => ℝ) 0).symm _
    rw [← h1.map_eq, ← h2.map_eq]
    exact ((h 0).prod (ih _ fun i => h _)).map h1.measurable

lemma expPi_ac (N : ℕ) {r : ℝ} (hr : 0 < r) : expPi N r ≪ volume := by
  have := isProbabilityMeasure_expMeasure hr
  refine pi_absolutelyContinuous_volume N _ fun _ => ?_
  unfold expMeasure gammaMeasure
  exact withDensity_absolutelyContinuous _ _

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {N : ℕ}

/-- Almost surely at most `dim P` constraints can be active at a common point. -/
lemma ae_card_active_le (G : P →ᵃ[ℝ] (Fin N → ℝ)) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ y ∂expPi N r, ∀ p : P, ∀ I : Finset (Fin N), (∀ e ∈ I, G p e = y e) →
      I.card ≤ Module.finrank ℝ P := by
  classical
  have key : ∀ I : Finset (Fin N), Module.finrank ℝ P < I.card →
      volume {y : Fin N → ℝ | ∃ p : P, ∀ e ∈ I, G p e = y e} = 0 := by
    intro I hI
    let res : (Fin N → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.funLeft ℝ ℝ (fun e : I => (e : Fin N))
    let H : P →ᵃ[ℝ] (I → ℝ) := res.toAffineMap.comp G
    let A : AffineSubspace ℝ (Fin N → ℝ) :=
      (AffineSubspace.map H ⊤).comap res.toAffineMap
    have hA : {y : Fin N → ℝ | ∃ p : P, ∀ e ∈ I, G p e = y e} = (A : Set (Fin N → ℝ)) := by
      ext y
      simp only [A, AffineSubspace.coe_comap, AffineSubspace.coe_map, AffineSubspace.top_coe,
        image_univ, mem_preimage, mem_range, mem_setOf_eq]
      refine exists_congr fun p => ?_
      constructor
      · intro h; ext e; exact h e e.2
      · intro h e he; exact congrFun h ⟨e, he⟩
    rw [hA]
    refine Measure.addHaar_affineSubspace volume A fun htop => ?_
    have hsurj : ∀ z : I → ℝ, ∃ p : P, H p = z := by
      intro z
      have hy : (fun e => if h : e ∈ I then z ⟨e, h⟩ else 0) ∈ (A : Set (Fin N → ℝ)) := by
        rw [htop]; trivial
      rw [← hA] at hy
      obtain ⟨p, hp⟩ := hy
      refine ⟨p, funext fun e => ?_⟩
      have := hp e e.2
      simpa [H, res, LinearMap.funLeft_apply] using this
    have hlin : Function.Surjective H.linear := H.linear_surjective_iff.2 hsurj
    have := H.linear.finrank_le_finrank_of_surjective hlin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    omega
  have h0 : ∀ᵐ y ∂expPi N r, ∀ I : Finset (Fin N), Module.finrank ℝ P < I.card →
      y ∉ {y : Fin N → ℝ | ∃ p : P, ∀ e ∈ I, G p e = y e} := by
    rw [ae_all_iff]
    intro I
    by_cases hI : Module.finrank ℝ P < I.card
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (expPi_ac N hr (key I hI))] with y hy _
      exact hy
    · exact Eventually.of_forall fun y h => absurd h hI
  filter_upwards [h0] with y hy p I hp
  by_contra h
  exact hy I (not_le.1 h) ⟨p, hp⟩

/-- `p` is a point of `S` satisfying the constraints `y`, at least as good as every point
of `K` satisfying the constraints `z`. -/
def optSet (K S : Set P) (G : P →ᵃ[ℝ] (Fin N → ℝ)) (Φ : P → ℝ) :
    Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {x | ∃ p ∈ S, G p ≤ x.2 ∧ ∀ q ∈ K, G q ≤ x.1 → Φ q ≤ Φ p}

lemma measurableSet_optSet {K S : Set P} (hK : IsCompact K) (hS : IsCompact S)
    {G : P →ᵃ[ℝ] (Fin N → ℝ)} {Φ : P → ℝ} (hΦ : Continuous Φ) :
    MeasurableSet (optSet K S G Φ) := by
  have hG : Continuous G := G.continuous_of_finiteDimensional
  -- closedness of value sets
  have hclosed : ∀ (T : Set P), IsCompact T → ∀ a : ℝ,
      IsClosed {y : Fin N → ℝ | ∃ p ∈ T, G p ≤ y ∧ a ≤ Φ p} := by
    intro T hT a
    have : CompactSpace T := isCompact_iff_compactSpace.1 hT
    have hc : IsClosed {x : T × (Fin N → ℝ) | G x.1 ≤ x.2 ∧ a ≤ Φ x.1} :=
      (isClosed_le (hG.comp (continuous_subtype_val.comp continuous_fst)) continuous_snd).inter
      (isClosed_le continuous_const (hΦ.comp (continuous_subtype_val.comp continuous_fst)))
    have := isClosedMap_snd_of_compactSpace (X := T) (Y := Fin N → ℝ) _ hc
    convert this using 1
    ext y
    constructor
    · rintro ⟨p, hp, h⟩; exact ⟨(⟨p, hp⟩, y), h, rfl⟩
    · rintro ⟨⟨p, y'⟩, h, rfl⟩; exact ⟨p, p.2, h⟩
  have hfeas : IsClosed {y : Fin N → ℝ | ∃ p ∈ S, G p ≤ y} := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS
    have hc : IsClosed {x : S × (Fin N → ℝ) | G x.1 ≤ x.2} :=
      isClosed_le (hG.comp (continuous_subtype_val.comp continuous_fst)) continuous_snd
    have := isClosedMap_snd_of_compactSpace (X := S) (Y := Fin N → ℝ) _ hc
    convert this using 1
    ext y
    constructor
    · rintro ⟨p, hp, h⟩; exact ⟨(⟨p, hp⟩, y), h, rfl⟩
    · rintro ⟨⟨p, y'⟩, h, rfl⟩; exact ⟨p, p.2, h⟩
  have heq : optSet K S G Φ = {x | ∃ p ∈ S, G p ≤ x.2} ∩
      ⋂ a : ℚ, ({x | ∃ p ∈ K, G p ≤ x.1 ∧ (a:ℝ) ≤ Φ p}ᶜ ∪
        {x | ∃ p ∈ S, G p ≤ x.2 ∧ (a:ℝ) ≤ Φ p}) := by
    ext ⟨z, y⟩
    simp only [optSet, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨p, hp, hpy, hopt⟩
      refine ⟨⟨p, hp, hpy⟩, fun a => ?_⟩
      by_cases h : ∃ q ∈ K, G q ≤ z ∧ (a:ℝ) ≤ Φ q
      · obtain ⟨q, hq, hqz, haq⟩ := h
        exact Or.inr ⟨p, hp, hpy, haq.trans (hopt q hq hqz)⟩
      · exact Or.inl h
    · rintro ⟨⟨p₀, hp₀, hp₀y⟩, h⟩
      have hTc : IsCompact (S ∩ {p | G p ≤ y}) := hS.inter_right (isClosed_le hG continuous_const)
      obtain ⟨p, ⟨hp, hpy⟩, hmax⟩ := hTc.exists_isMaxOn ⟨p₀, hp₀, hp₀y⟩ hΦ.continuousOn
      refine ⟨p, hp, hpy, fun q hq hqz => ?_⟩
      by_contra hlt
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (not_le.1 hlt)
      rcases h a with h' | ⟨p', hp', hp'y, hap'⟩
      · exact h' ⟨q, hq, hqz, ha2.le⟩
      · exact absurd (hap'.trans (hmax ⟨hp', hp'y⟩)) (not_le.2 ha1)
  rw [heq]
  refine (hfeas.preimage continuous_snd).measurableSet.inter (MeasurableSet.iInter fun a => ?_)
  exact ((hclosed K hK a).preimage continuous_fst).measurableSet.compl.union
    ((hclosed S hS a).preimage continuous_snd).measurableSet

/-- A maximiser for constraints `y` stays one for weaker constraints `u ≥ y` which agree
with `y` on the active constraints. -/
lemma opt_of_active {K : Set P} {G : P →ᵃ[ℝ] (Fin N → ℝ)} {Φ : P → ℝ}
    (hconv : StrictConcaveOn ℝ K Φ) {p q : P} {y u : Fin N → ℝ} (hp : p ∈ K) (hq : q ∈ K)
    (hpy : G p ≤ y) (hyu : y ≤ u) (hact : ∀ e, G p e = y e → u e = y e)
    (hopt : ∀ q ∈ K, G q ≤ y → Φ q ≤ Φ p) (hqu : G q ≤ u) (hΦ : Φ p ≤ Φ q) : q = p := by
  by_contra hne
  have hev : ∀ᶠ θ in 𝓝[>] (0:ℝ), θ < 1 ∧ G (AffineMap.lineMap p q θ) ≤ y := by
    refine Eventually.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)) ?_
    have : ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ e, G (AffineMap.lineMap p q θ) e ≤ y e := by
      rw [eventually_all]
      intro e
      have hcomb : ∀ θ : ℝ, G (AffineMap.lineMap p q θ) e = G p e + θ * (G q e - G p e) := by
        intro θ
        rw [AffineMap.apply_lineMap]
        simp [AffineMap.lineMap_apply_module']
        ring
      simp_rw [hcomb]
      rcases (hpy e).lt_or_eq with h | h
      · have ht : Tendsto (fun θ : ℝ => G p e + θ * (G q e - G p e)) (𝓝[>] 0) (𝓝 (G p e)) := by
          have : Continuous fun θ : ℝ => G p e + θ * (G q e - G p e) := by fun_prop
          have := this.tendsto 0
          simp only [zero_mul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact (ht.eventually_lt_const h).mono fun _ h => h.le
      · have hqy : G q e ≤ y e := (hqu e).trans_eq (hact e h)
        filter_upwards [self_mem_nhdsWithin] with θ hθ
        have : θ * (G q e - G p e) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hθ) (by linarith)
        linarith
    exact this.mono fun θ h => h
  obtain ⟨θ, ⟨h1, h2⟩, h0⟩ := (hev.and self_mem_nhdsWithin).exists
  have h0' : (0:ℝ) < θ := h0
  have hlm : AffineMap.lineMap p q θ = (1 - θ) • p + θ • q := AffineMap.lineMap_apply_module _ _ _
  have hmem : AffineMap.lineMap p q θ ∈ K := by
    rw [hlm]
    exact hconv.1 hp hq (by linarith) h0'.le (by ring)
  have hs := hconv.2 hp hq (Ne.symm hne) (show 0 < 1 - θ by linarith) h0' (by ring)
  rw [← hlm, smul_eq_mul, smul_eq_mul] at hs
  have h3 := hopt _ hmem h2
  have h4 : θ * Φ p ≤ θ * Φ q := mul_le_mul_of_nonneg_left hΦ h0'.le
  nlinarith

/-- Swapping the two copies on the coordinates of `σ`. -/
lemma measurePreserving_swap (σ : Finset (Fin N)) :
    MeasurePreserving (fun x : (Fin N → ℝ) × (Fin N → ℝ) =>
        (σ.piecewise x.2 x.1, σ.piecewise x.1 x.2))
      ((expPi N (1/2)).prod (expPi N (1/2))) ((expPi N (1/2)).prod (expPi N (1/2))) := by
  have := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1/2 by norm_num)
  have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)
    (fun _ => expMeasure (1/2)) (fun _ => expMeasure (1/2))
  have hs : MeasurePreserving (fun (z : Fin N → ℝ × ℝ) (i : Fin N) =>
        (if i ∈ σ then Prod.swap else id) (z i))
      (Measure.pi fun _ => (expMeasure (1/2)).prod (expMeasure (1/2)))
      (Measure.pi fun _ => (expMeasure (1/2)).prod (expMeasure (1/2))) := by
    refine measurePreserving_pi _ _ fun i => ?_
    split_ifs
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have := (h.comp hs).comp (h.symm _)
  unfold expPi
  convert this using 1
  funext x
  ext i <;> by_cases hi : i ∈ σ <;>
    simp [Function.comp, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
      Finset.piecewise, hi]

/-- Lemma 3.2. -/
theorem half_lemma {K : Set P} (hK : IsCompact K) (G : P →ᵃ[ℝ] (Fin N → ℝ)) {Φ : P → ℝ}
    (hΦ : Continuous Φ) (hconv : StrictConcaveOn ℝ K Φ) (z : ℝ) :
    (expPi N 1).real {y | ∃ p ∈ K, G p ≤ y ∧ (∀ q ∈ K, G q ≤ y → Φ q ≤ Φ p) ∧
        z ≤ ∑ e, max (G p e) 0}
      ≤ 2 ^ Module.finrank ℝ P * exp (-z / 2) := by
  classical
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have := isProbabilityMeasure_expMeasure hhalf
  have := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  have := isProbabilityMeasure_expPi N hhalf
  have := isProbabilityMeasure_expPi N (show (0:ℝ) < 1 by norm_num)
  set k := Module.finrank ℝ P with hk
  have hG : Continuous G := G.continuous_of_finiteDimensional
  set S := K ∩ {p | z ≤ ∑ e, max (G p e) 0} with hSdef
  have hS : IsCompact S := hK.inter_right (isClosed_le continuous_const (by fun_prop))
  set B := {y : Fin N → ℝ | ∃ p ∈ K, G p ≤ y ∧ (∀ q ∈ K, G q ≤ y → Φ q ≤ Φ p) ∧
        z ≤ ∑ e, max (G p e) 0} with hB
  have hBm : MeasurableSet B := by
    have : B = (fun y => (y, y)) ⁻¹' optSet K S G Φ := by
      ext y
      simp only [hB, optSet, hSdef, mem_setOf_eq, mem_preimage, mem_inter_iff]
      constructor
      · rintro ⟨p, hp, h1, h2, h3⟩; exact ⟨p, ⟨hp, h3⟩, h1, h2⟩
      · rintro ⟨p, ⟨hp, h3⟩, h1, h2⟩; exact ⟨p, hp, h1, h2, h3⟩
    rw [this]
    exact (measurableSet_optSet hK hS hΦ).preimage (by fun_prop)
  set μ2 := (expPi N (1/2)).prod (expPi N (1/2)) with hμ2
  set mn : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) := fun x i => min (x.1 i) (x.2 i) with hmn
  have hmnm : Measurable mn := by rw [hmn]; fun_prop
  have hmin : MeasurePreserving mn μ2 (expPi N 1) := by
    have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)
      (fun _ => expMeasure (1/2)) (fun _ => expMeasure (1/2))
    have hm : MeasurePreserving (fun (z : Fin N → ℝ × ℝ) (i : Fin N) => min (z i).1 (z i).2)
        (Measure.pi fun _ => (expMeasure (1/2)).prod (expMeasure (1/2))) (expPi N 1) :=
      measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_min_exp⟩
    exact hm.comp (h.symm _)
  set C : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
    (fun x => (x.1, fun i => min (x.1 i) (x.2 i))) ⁻¹' optSet K S G Φ with hC
  have hCm : MeasurableSet C := (measurableSet_optSet hK hS hΦ).preimage (by fun_prop)
  -- the second half is an independent test
  have hCle : μ2.real C ≤ exp (-z / 2) := by
    have hsec : ∀ a : Fin N → ℝ, expPi N (1/2) (Prod.mk a ⁻¹' C) ≤ ENNReal.ofReal (exp (-z/2)) := by
      intro a
      rcases (Prod.mk a ⁻¹' C).eq_empty_or_nonempty with h | ⟨b₀, hb₀⟩
      · rw [h]; simp
      obtain ⟨p, hpS, hp2, hpopt⟩ := hb₀
      have hpa : G p ≤ a := hp2.trans fun i => min_le_left _ _
      have hsub : Prod.mk a ⁻¹' C ⊆ Set.pi univ fun i => Ici (G p i) := by
        rintro b ⟨q, hqS, hq2, hqopt⟩ i _
        have hqa : G q ≤ a := hq2.trans fun i => min_le_left _ _
        have hqp : q = p :=
          opt_of_active (u := a) hconv hpS.1 hqS.1 hpa le_rfl (fun _ _ => rfl) hpopt hqa
            (hqopt p hpS.1 hpa)
        subst hqp
        exact (hq2 i).trans (min_le_right _ _)
      refine (measure_mono hsub).trans ?_
      rw [expPi, Measure.pi_pi]
      have : ∀ i, expMeasure (1/2) (Ici (G p i))
          = ENNReal.ofReal (exp (-(1/2 * max (G p i) 0))) := by
        intro i
        rw [← expMeasure_real_Ici hhalf, ofReal_measureReal]
      simp_rw [this]
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      linarith [show z ≤ ∑ e, max (G p e) 0 from hpS.2]
    have : μ2 C ≤ ENNReal.ofReal (exp (-z/2)) := by
      rw [hμ2, Measure.prod_apply hCm]
      refine (lintegral_mono hsec).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le this
  -- counting the good swaps
  have hae : ∀ᵐ x ∂μ2, ∀ p : P, ∀ I : Finset (Fin N), (∀ e ∈ I, G p e = mn x e) → I.card ≤ k :=
    hmin.quasiMeasurePreserving.ae (ae_card_active_le G one_pos)
  set sw := fun (σ : Finset (Fin N)) (x : (Fin N → ℝ) × (Fin N → ℝ)) =>
    (σ.piecewise x.2 x.1, σ.piecewise x.1 x.2)
  have hcount : ∀ᵐ x ∂μ2, (2:ℝ) ^ (N - k) * (mn ⁻¹' B).indicator (fun _ => (1:ℝ)) x
      ≤ ∑ σ : Finset (Fin N), (sw σ ⁻¹' C).indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [hae] with x hx
    have hnn : ∀ σ : Finset (Fin N), 0 ≤ (sw σ ⁻¹' C).indicator (fun _ => (1:ℝ)) x :=
      fun σ => indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hxB : x ∈ mn ⁻¹' B
    swap
    · rw [indicator_of_notMem hxB, mul_zero]
      exact Finset.sum_nonneg fun σ _ => hnn σ
    rw [indicator_of_mem hxB, mul_one]
    obtain ⟨p, hpK, hpy, hpopt, hpz⟩ := hxB
    set I : Finset (Fin N) := {e | G p e = mn x e} with hI
    have hIk : I.card ≤ k := hx p I fun e he => (Finset.mem_filter.1 he).2
    set τ : Finset (Fin N) := {e ∈ I | x.2 e < x.1 e} with hτ
    set good : Finset (Finset (Fin N)) := (Iᶜ).powerset.image fun ρ => τ ∪ ρ with hgood
    have hτI : τ ⊆ I := Finset.filter_subset _ _
    have hcard : good.card = 2 ^ (N - I.card) := by
      rw [hgood, Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_compl,
        Fintype.card_fin]
      intro a ha b hb hab
      have key : ∀ c ∈ (Iᶜ).powerset, (τ ∪ c) \ I = c := by
        intro c hc
        have hcI := Finset.mem_powerset.1 hc
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact absurd (hτI h) hn
          · exact h
        · intro h; exact ⟨Or.inr h, Finset.mem_compl.1 (hcI h)⟩
      rw [← key a ha, ← key b hb]
      exact congrArg (· \ I) hab
    have hmem : ∀ σ ∈ good, x ∈ sw σ ⁻¹' C := by
      intro σ hσ
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hσ
      have hρI := Finset.mem_powerset.1 hρ
      have huv : (fun i => min ((sw (τ ∪ ρ) x).1 i) ((sw (τ ∪ ρ) x).2 i)) = mn x := by
        funext i
        by_cases hi : i ∈ τ ∪ ρ <;> simp [sw, Finset.piecewise, hi, mn, min_comm]
      have hyu : mn x ≤ (sw (τ ∪ ρ) x).1 := by
        rw [← huv]; exact fun i => min_le_left _ _
      have hact : ∀ e, G p e = mn x e → (sw (τ ∪ ρ) x).1 e = mn x e := by
        intro e he
        have heI : e ∈ I := by simp [hI, he]
        have heρ : e ∉ ρ := fun h => Finset.mem_compl.1 (hρI h) heI
        by_cases hlt : x.2 e < x.1 e
        · have : e ∈ τ ∪ ρ :=
            Finset.mem_union_left _ (Finset.mem_filter.2 ⟨heI, hlt⟩)
          simp [sw, Finset.piecewise, this, mn, min_eq_right hlt.le]
        · have : e ∉ τ ∪ ρ := by
            simp [hτ, hlt, heρ]
          simp [sw, Finset.piecewise, this, mn, min_eq_left (not_lt.1 hlt)]
      refine ⟨p, ⟨hpK, hpz⟩, ?_, fun q hq hqu => ?_⟩
      · change G p ≤ fun i => min ((sw (τ ∪ ρ) x).1 i) ((sw (τ ∪ ρ) x).2 i)
        rw [huv]; exact hpy
      · by_contra hlt
        have hqp : q = p := opt_of_active hconv hpK hq hpy hyu hact hpopt hqu (not_le.1 hlt).le
        exact hlt (hqp ▸ le_rfl)
    calc (2:ℝ) ^ (N - k) ≤ 2 ^ (N - I.card) := pow_le_pow_right₀ one_le_two (by omega)
      _ = (good.card : ℝ) := by rw [hcard]; push_cast; rfl
      _ = ∑ σ ∈ good, (sw σ ⁻¹' C).indicator (fun _ => (1:ℝ)) x := by
          rw [Finset.sum_congr rfl fun σ hσ => indicator_of_mem (hmem σ hσ) _]
          simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ => hnn σ
  have hswm : ∀ σ, MeasurableSet (sw σ ⁻¹' C) := fun σ =>
    hCm.preimage (measurePreserving_swap σ).measurable
  have hint : ∀ (s : Set ((Fin N → ℝ) × (Fin N → ℝ))), MeasurableSet s →
      Integrable (s.indicator fun _ => (1:ℝ)) μ2 := fun s hs =>
    (integrable_const 1).indicator hs
  have h1 := integral_mono_ae ((hint _ (hBm.preimage hmnm)).const_mul ((2:ℝ) ^ (N - k)))
    (integrable_finsetSum _ fun σ _ => hint _ (hswm σ)) hcount
  rw [integral_const_mul, integral_finsetSum _ fun σ _ => hint _ (hswm σ)] at h1
  have h2 : ∫ x, (mn ⁻¹' B).indicator (fun _ => (1:ℝ)) x ∂μ2 = (expPi N 1).real B := by
    change ∫ x, (mn ⁻¹' B).indicator (1 : (Fin N → ℝ) × (Fin N → ℝ) → ℝ) x ∂μ2 = _
    rw [integral_indicator_one (hBm.preimage hmnm), measureReal_def, measureReal_def,
      hmin.measure_preimage hBm.nullMeasurableSet]
  have h3 : ∀ σ, ∫ x, (sw σ ⁻¹' C).indicator (fun _ => (1:ℝ)) x ∂μ2 = μ2.real C := by
    intro σ
    change ∫ x, (sw σ ⁻¹' C).indicator (1 : (Fin N → ℝ) × (Fin N → ℝ) → ℝ) x ∂μ2 = _
    rw [integral_indicator_one (hswm σ), measureReal_def, measureReal_def,
      (measurePreserving_swap σ).measure_preimage hCm.nullMeasurableSet]
  rw [h2, Finset.sum_congr rfl fun σ _ => h3 σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  have h4 : (2:ℝ) ^ N ≤ 2 ^ (N - k) * 2 ^ k := by
    rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
  have h5 : (2:ℝ) ^ (N - k) * (expPi N 1).real B ≤ 2 ^ (N - k) * (2 ^ k * exp (-z / 2)) := by
    refine h1.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul h4 hCle measureReal_nonneg (by positivity)
  exact le_of_mul_le_mul_left h5 (by positivity)

end RandomAssignment
