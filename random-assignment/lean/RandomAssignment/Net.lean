module

public import RandomAssignment.Half
public import RandomAssignment.Basic

/-!
# The net argument (Lemma 3.3 of the article)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal

namespace RandomAssignment

/-- Volume packing bound in a finite dimensional normed space. -/
lemma card_le_of_separated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (s : Finset F) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R) (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r < dist x y) :
    (s.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ F := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  set μ : Measure F := Measure.addHaar
  set k := Module.finrank ℝ F
  have hdisj : (s : Set F).PairwiseDisjoint fun x => Metric.ball x (r/2) := by
    intro x hx y hy hxy
    exact Metric.ball_disjoint_ball (by linarith [hsep x hx y hy hxy])
  have hsub : (⋃ x ∈ s, Metric.ball x (r/2)) ⊆ Metric.ball (0:F) (R + r/2) := by
    refine iUnion₂_subset fun x hx => Metric.ball_subset_ball' ?_
    rw [dist_zero_right]; linarith [hs x hx]
  have h := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball] at h
  have h1 : ∀ x : F, μ (Metric.ball x (r/2))
      = ENNReal.ofReal ((r/2) ^ k) * μ (Metric.ball 0 1) := fun x =>
    Measure.addHaar_ball_of_pos μ x (by positivity)
  rw [sum_congr rfl fun x _ => h1 x, sum_const, nsmul_eq_mul,
    Measure.addHaar_ball_of_pos μ (0:F) (show 0 < R + r/2 by linarith), ← mul_assoc] at h
  have h2 := (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos μ (0:F) one_pos).ne'
    measure_ball_lt_top.ne).1 h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : (1 + 2 * R / r) ^ k * (r/2) ^ k = (R + r/2) ^ k := by
    rw [← mul_pow]; congr 1; field_simp; ring
  rw [← h3] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- A finite net of a bounded subset of a translate of a subspace, for the `ℓ¹` distance. -/
lemma exists_net {N : ℕ} (S : Submodule ℝ (Fin N → ℝ)) (a : Fin N → ℝ) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 < r) (D : Set (Fin N → ℝ)) (hDS : ∀ g ∈ D, g - a ∈ S)
    (hDR : ∀ g ∈ D, ∑ e, |g e| ≤ R) :
    ∃ t : Finset (Fin N → ℝ), (t.card : ℝ) ≤ (1 + 2 * (2 * R) / r) ^ Module.finrank ℝ S ∧
      ∀ g ∈ D, ∃ b ∈ t, ∑ e, |g e - b e| ≤ r := by
  classical
  rcases D.eq_empty_or_nonempty with h | ⟨g₀, hg₀⟩
  · exact ⟨∅, by simpa using pow_nonneg (by positivity) _, by simp [h]⟩
  set Φ := (WithLp.linearEquiv 1 ℝ (Fin N → ℝ)).symm with hΦ
  set F := S.map (Φ : (Fin N → ℝ) →ₗ[ℝ] PiLp 1 fun _ : Fin N => ℝ) with hF
  have hrank : Module.finrank ℝ F = Module.finrank ℝ S := Φ.finrank_map_eq S
  have hnorm : ∀ g h : Fin N → ℝ, ‖Φ g - Φ h‖ = ∑ e, |g e - h e| := by
    intro g h
    rw [PiLp.norm_eq_of_L1]
    exact sum_congr rfl fun e _ => by simp [hΦ]
  set ok : Finset (Fin N → ℝ) → Prop := fun t =>
    (∀ b ∈ t, b ∈ D) ∧ ∀ b ∈ t, ∀ c ∈ t, b ≠ c → r < ∑ e, |b e - c e|
  have hcard : ∀ t, ok t → (t.card : ℝ) ≤ (1 + 2 * (2 * R) / r) ^ Module.finrank ℝ S := by
    intro t ht
    have hmem : ∀ b ∈ t, Φ b - Φ g₀ ∈ F := by
      intro b hb
      refine ⟨b - g₀, ?_, by simp⟩
      have := S.sub_mem (hDS b (ht.1 b hb)) (hDS g₀ hg₀)
      simpa using this
    set f : {x // x ∈ t} → F := fun b => ⟨Φ b.1 - Φ g₀, hmem b.1 b.2⟩ with hf
    have hfinj : Function.Injective f := by
      intro x y h
      have := Subtype.ext_iff.1 h
      simp only [hf] at this
      exact Subtype.ext (Φ.injective (sub_left_inj.1 this))
    have := card_le_of_separated (F := F) (t.attach.image f) (R := 2 * R) (by positivity) hr
      (fun x hx => by
        obtain ⟨b, _, rfl⟩ := mem_image.1 hx
        change ‖Φ b.1 - Φ g₀‖ ≤ 2 * R
        rw [hnorm]
        have h1 : ∑ e, |b.1 e - g₀ e| ≤ ∑ e, |b.1 e| + ∑ e, |g₀ e| := by
          rw [← sum_add_distrib]; exact sum_le_sum fun e _ => abs_sub _ _
        linarith [hDR _ (ht.1 _ b.2), hDR _ hg₀])
      (fun x hx y hy hxy => by
        obtain ⟨b, _, rfl⟩ := mem_image.1 hx
        obtain ⟨c, _, rfl⟩ := mem_image.1 hy
        change r < dist (Φ b.1 - Φ g₀) (Φ c.1 - Φ g₀)
        rw [dist_eq_norm, sub_sub_sub_cancel_right, hnorm]
        exact ht.2 _ b.2 _ c.2 fun h => hxy (congrArg f (Subtype.ext h)))
    rwa [card_image_of_injective _ hfinj, card_attach, hrank] at this
  -- a separated set of maximal size is a net
  set bound := (1 + 2 * (2 * R) / r) ^ Module.finrank ℝ S
  have hex : ∃ m : ℕ, (∃ t, ok t ∧ t.card = m) ∧ ∀ t, ok t → t.card ≤ m := by
    have hbdd : BddAbove {m : ℕ | ∃ t, ok t ∧ t.card = m} := by
      refine ⟨⌈bound⌉₊, ?_⟩
      rintro m ⟨t, ht, rfl⟩
      exact_mod_cast (hcard t ht).trans (Nat.le_ceil _)
    have hne : {m : ℕ | ∃ t, ok t ∧ t.card = m}.Nonempty := ⟨0, ∅, by simp [ok], rfl⟩
    exact ⟨_, Nat.sSup_mem hne hbdd, fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩⟩
  obtain ⟨m, ⟨t, ht, htm⟩, hmax⟩ := hex
  refine ⟨t, hcard t ht, fun g hg => ?_⟩
  by_contra hno
  push Not at hno
  have hgt : g ∉ t := fun h => by
    have := hno g h
    simp at this
    linarith
  have hok : ok (insert g t) := by
    refine ⟨fun b hb => ?_, fun b hb c hc hbc => ?_⟩
    · rcases mem_insert.1 hb with rfl | hb
      · exact hg
      · exact ht.1 b hb
    · rcases mem_insert.1 hb with h | hb <;> rcases mem_insert.1 hc with h' | hc
      · exact absurd (h.trans h'.symm) hbc
      · rw [h]; exact hno c hc
      · rw [h']
        have := hno b hb
        simp_rw [abs_sub_comm (b _)]
        exact this
      · exact ht.2 b hb c hc hbc
  have := hmax _ hok
  rw [card_insert_of_notMem hgt] at this
  omega

/-- Lemma 3.3: prices in a bounded part of a `k`-dimensional affine space with a large
positive part are very unlikely to satisfy the constraints. -/
theorem net_bound {N : ℕ} (S : Submodule ℝ (Fin N → ℝ)) (a : Fin N → ℝ) {R τ : ℝ} (hR : 0 ≤ R)
    (hτ : 0 < τ) :
    (expPi N 1).real {w | ∃ g : Fin N → ℝ, g - a ∈ S ∧ ∑ e, |g e| ≤ R ∧ g ≤ w ∧
        τ ≤ ∑ e, max (g e) 0}
      ≤ (2 * (1 + 16 * R / τ)) ^ Module.finrank ℝ S * rexp (-τ / 4) := by
  classical
  have := isProbabilityMeasure_expPi N (show (0:ℝ) < 1 by norm_num)
  set k := Module.finrank ℝ S with hk
  set ψ : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] S :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).trans (Module.finBasis ℝ S).equivFun.symm
  set L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin N → ℝ) := S.subtype ∘ₗ ψ.toLinearMap with hL
  set G : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] (Fin N → ℝ) :=
    L.toAffineMap + AffineMap.const ℝ _ a with hG
  have hGapp : ∀ p, G p = L p + a := fun p => rfl
  have hLinj : Function.Injective L := S.injective_subtype.comp ψ.injective
  set K : Set (EuclideanSpace ℝ (Fin k)) := {p | ∑ e, |G p e| ≤ R} with hK
  have hGc : Continuous G := G.continuous_of_finiteDimensional
  have hKc : IsCompact K := by
    have hcl : IsClosed K := isClosed_le (by fun_prop) continuous_const
    obtain ⟨c, hc0, hc⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hLinj)
    refine Metric.isCompact_of_isClosed_isBounded hcl ?_
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin k)))
      (r := c * (R + ‖a‖))).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff]
    have h1 := hc.le_mul_dist p 0
    rw [dist_zero_right, map_zero, dist_zero_right] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ c.coe_nonneg)
    have h2 : ‖G p‖ ≤ R := by
      refine (pi_norm_le_iff_of_nonneg hR).2 fun e => ?_
      exact (single_le_sum (f := fun e => |G p e|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ e)).trans hp
    have h3 : L p = G p - a := by rw [hGapp, add_sub_cancel_right]
    rw [h3]
    exact (norm_sub_le _ _).trans (by linarith)
  have hKconv : Convex ℝ K := by
    intro p hp q hq α β hα hβ hαβ
    have hcomb : G (α • p + β • q) = α • G p + β • G q := by
      have hβ' : β = 1 - α := by linarith
      simp only [hGapp, map_add, map_smul]
      funext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ']
      ring
    change ∑ e, |G (α • p + β • q) e| ≤ R
    rw [hcomb]
    have h1 : ∑ e, |(α • G p + β • G q) e| ≤ α * ∑ e, |G p e| + β * ∑ e, |G q e| := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      change |α * G p e + β * G q e| ≤ α * |G p e| + β * |G q e|
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (show ∑ e, |G p e| ≤ R from hp) hα
    have h3 := mul_le_mul_of_nonneg_left (show ∑ e, |G q e| ≤ R from hq) hβ
    have h4 : α * R + β * R = R := by rw [← add_mul, hαβ, one_mul]
    linarith
  -- the net
  obtain ⟨t, htc, htnet⟩ := exists_net S a hR (show 0 < τ/4 by positivity)
    {g | g - a ∈ S ∧ ∑ e, |g e| ≤ R} (fun g hg => hg.1) (fun g hg => hg.2)
  have htc' : (t.card : ℝ) ≤ (1 + 16 * R / τ) ^ k := by
    refine htc.trans_eq ?_
    congr 2; field_simp; ring
  obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
  set δ := τ / (4 * (M ^ 2 + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδM : ∀ p ∈ K, δ * ‖p‖ ^ 2 ≤ τ / 4 := by
    intro p hp
    have h1 : ‖p‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM p hp) 2
    have h2 := mul_le_mul_of_nonneg_left (show ‖p‖ ^ 2 ≤ M ^ 2 + 1 by linarith) hδ.le
    have h3 : δ * (M ^ 2 + 1) = τ / 4 := by rw [hδdef]; field_simp
    linarith
  set Φ : (Fin N → ℝ) → EuclideanSpace ℝ (Fin k) → ℝ := fun b p =>
    (∑ e, if 0 < b e then G p e else 0) - δ * ‖p‖ ^ 2 with hΦ
  have hΦc : ∀ b, Continuous (Φ b) := by
    intro b
    simp only [hΦ]
    have h1 : Continuous fun p => ∑ e, if 0 < b e then G p e else 0 := by
      apply continuous_finsetSum
      intro e _
      by_cases h : 0 < b e
      · simp only [if_pos h]; exact (continuous_apply e).comp hGc
      · simp only [if_neg h]; exact continuous_const
    exact h1.sub (continuous_const.mul (continuous_norm.pow 2))
  have hsq : StrictConvexOn ℝ Set.univ fun p : EuclideanSpace ℝ (Fin k) => ‖p‖ ^ 2 := by
    refine ⟨convex_univ, fun p _ q _ hpq α β hα hβ hαβ => ?_⟩
    have hβ' : β = 1 - α := by linarith
    have key : ‖α • p + β • q‖ ^ 2 = α * ‖p‖ ^ 2 + β * ‖q‖ ^ 2 - α * β * ‖p - q‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs, hβ']
      ring
    have : 0 < α * β * ‖p - q‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hpq)
      positivity
    simp only [smul_eq_mul]
    linarith
  have hΦs : ∀ b, StrictConcaveOn ℝ K (Φ b) := by
    intro b
    refine ⟨hKconv, fun p _ q _ hpq α β hα hβ hαβ => ?_⟩
    have hsq' := hsq.2 (Set.mem_univ p) (Set.mem_univ q) hpq hα hβ hαβ
    have hβ' : β = 1 - α := by linarith
    have hlin : (∑ e, if 0 < b e then G (α • p + β • q) e else 0)
        = α * (∑ e, if 0 < b e then G p e else 0)
          + β * (∑ e, if 0 < b e then G q e else 0) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      split_ifs
      · simp only [hGapp, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ']
        ring
      · ring
    simp only [smul_eq_mul] at hsq' ⊢
    simp only [hΦ]
    rw [hlin]
    have := mul_lt_mul_of_pos_left hsq' hδ
    linarith
  set bad : (Fin N → ℝ) → Set (Fin N → ℝ) := fun b => {y | ∃ p ∈ K, G p ≤ y ∧
    (∀ q ∈ K, G q ≤ y → Φ b q ≤ Φ b p) ∧ τ / 2 ≤ ∑ e, max (G p e) 0}
  have hsub : {w | ∃ g : Fin N → ℝ, g - a ∈ S ∧ ∑ e, |g e| ≤ R ∧ g ≤ w ∧
      τ ≤ ∑ e, max (g e) 0} ⊆ ⋃ b ∈ t, bad b := by
    rintro w ⟨g, hgS, hgR, hgw, hgτ⟩
    obtain ⟨b, hbt, hb⟩ := htnet g ⟨hgS, hgR⟩
    obtain ⟨p, hp⟩ : ∃ p, G p = g := by
      refine ⟨ψ.symm ⟨g - a, hgS⟩, ?_⟩
      rw [hGapp, hL]
      simp
    have hpK : p ∈ K := by change ∑ e, |G p e| ≤ R; rw [hp]; exact hgR
    have hΦmass : ∀ q, Φ b q ≤ ∑ e, max (G q e) 0 := by
      intro q
      have h1 : (∑ e, if 0 < b e then G q e else 0) ≤ ∑ e, max (G q e) 0 := by
        refine sum_le_sum fun e _ => ?_
        split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
      have h2 : 0 ≤ δ * ‖q‖ ^ 2 := by positivity
      simp only [hΦ]
      linarith
    have hΦp : τ / 2 ≤ Φ b p := by
      have h1 : ∑ e, max (g e) 0 - ∑ e, |g e - b e| ≤ ∑ e, if 0 < b e then g e else 0 := by
        rw [← sum_sub_distrib]
        refine sum_le_sum fun e _ => ?_
        have h2 := le_abs_self (g e - b e)
        have h3 := neg_abs_le (g e - b e)
        split_ifs with h
        · rcases le_total (g e) 0 with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith [abs_nonneg (g e - b e)]
        · rcases le_total (g e) 0 with h' | h'
          · rw [max_eq_right h']; linarith [abs_nonneg (g e - b e)]
          · rw [max_eq_left h']; linarith [not_lt.1 h]
      have h4 := hδM p hpK
      simp only [hΦ, hp]
      linarith
    have hTc : IsCompact (K ∩ {q | G q ≤ w}) := hKc.inter_right (isClosed_le hGc continuous_const)
    obtain ⟨p', ⟨hp'K, hp'w⟩, hmax⟩ :=
      hTc.exists_isMaxOn ⟨p, hpK, show G p ≤ w by rw [hp]; exact hgw⟩ (hΦc b).continuousOn
    refine mem_iUnion₂.2 ⟨b, hbt, p', hp'K, hp'w, fun q hq hqw => hmax ⟨hq, hqw⟩, ?_⟩
    exact hΦp.trans ((hmax ⟨hpK, show G p ≤ w by rw [hp]; exact hgw⟩).trans (hΦmass p'))
  have hbad : ∀ b, (expPi N 1).real (bad b) ≤ 2 ^ k * rexp (-τ / 4) := by
    intro b
    have := half_lemma hKc G (hΦc b) (hΦs b) (τ/2)
    rw [finrank_euclideanSpace_fin] at this
    refine this.trans_eq ?_
    congr 2; ring
  calc _ ≤ (expPi N 1).real (⋃ b ∈ t, bad b) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ b ∈ t, (expPi N 1).real (bad b) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ t, 2 ^ k * rexp (-τ / 4) := sum_le_sum fun b _ => hbad b
    _ = t.card * (2 ^ k * rexp (-τ / 4)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (1 + 16 * R / τ) ^ k * (2 ^ k * rexp (-τ / 4)) :=
        mul_le_mul_of_nonneg_right htc' (by positivity)
    _ = (2 * (1 + 16 * R / τ)) ^ k * rexp (-τ / 4) := by rw [mul_pow]; ring

end RandomAssignment
