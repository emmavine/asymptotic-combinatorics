module

public import BoundedDegree.Local.ZeroFree.Basic
public import BoundedDegree.Local.ZeroFree.Gas

@[expose] public section

/-!
# `ZStep` from the polymer representation

`zStep_of_polymer`: the zero-free disc and the logarithm follow from a representation
`Ŵ(t; Λ_x) = e^{g(t)} · (hard-core gas with weights w(t, ·))` with small weights (`PolymerStep`:
Proposition I.11, Lemmas I.7 and I.8 of the article).
-/

namespace BoundedDegree.Local

open Finset Complex MeasureTheory
open scoped Real Classical ComplexConjugate

noncomputable section

/-- **What remains of § 7.** -/
def PolymerStep (Δ : ℕ) : Prop :=
  ∃ cmax > (0 : ℝ), ∀ c0, 0 < c0 → c0 ≤ cmax → ∃ (K : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ j a, Range Δ N j a →
    ∀ G ∈ regs N j, SmallNorm j rho0 G univ → ∀ x : ℝ, |x| ≤ c0 →
      ∃ (g : ℂ → ℂ) (w : ℂ → Finset (Fin N) → ℂ),
        DiffContOnCl ℂ g (Metric.ball 0 ((j : ℝ) ^ tau0)) ∧
        (∀ B, DiffContOnCl ℂ (fun t => w t B) (Metric.ball 0 ((j : ℝ) ^ tau0))) ∧
        g 0 = 0 ∧ (∀ B : Finset (Fin N), B.Nonempty → w 0 B = 0) ∧
        ∀ t ∈ Metric.closedBall (0 : ℂ) ((j : ℝ) ^ tau0),
          Small (w t) univ ∧ ‖g t‖ ≤ K * N ∧ What G j a x t = exp (g t) * gas (w t) univ

variable {α : Type*} [DecidableEq α]

lemma gas_eq_one {w : Finset α → ℂ} (h : ∀ B : Finset α, B.Nonempty → w B = 0) (C : Finset α) :
    gas w C = 1 := by
  unfold gas
  rw [sum_eq_single (∅ : Finset (Finset α))]
  · simp
  · intro P hP hne
    obtain ⟨B, hB⟩ := nonempty_iff_ne_empty.2 hne
    exact prod_eq_zero hB (h B (nonempty_iff_ne_empty.2 ((mem_families.1 hP).1 B hB).1))
  · intro h
    exact absurd (mem_families.2 ⟨by simp, by simp⟩) h

lemma logGas_eq_zero {w : Finset α → ℂ} (h : ∀ B : Finset α, B.Nonempty → w B = 0) (l : List α) :
    logGas w l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [logGas, ih, gas_eq_one h]

lemma continuousOn_logGas {w : ℂ → Finset α → ℂ} {C : Finset α} {U : Set ℂ}
    (hd : ∀ B, ContinuousOn (fun z => w z B) U) (hw : ∀ z ∈ U, Small (w z) C) :
    ∀ l : List α, l.Nodup → l.toFinset ⊆ C → ContinuousOn (fun z => logGas (w z) l) U := by
  have hg : ∀ D : Finset α, ContinuousOn (fun z => gas (w z) D) U := fun D => by
    unfold gas
    exact continuousOn_finsetSum _ fun P _ => continuousOn_finsetProd _ fun B _ => hd B
  intro l
  induction l with
  | nil => intro _ _; exact continuousOn_const
  | cons a l ih =>
    intro hn hC
    have hl : l.toFinset ⊆ C := fun x hx => hC (by rw [List.toFinset_cons]; exact mem_insert_of_mem hx)
    have ha : a ∉ l.toFinset := by rw [List.mem_toFinset]; exact (List.nodup_cons.mp hn).1
    refine (ih (List.nodup_cons.mp hn).2 hl).add (ContinuousOn.clog ?_ fun z hz => ?_)
    · exact (hg _).div (hg _) fun z hz => (gas_ratio (w z) C (hw z hz) _ hl).1
    · have hr := ((gas_ratio (w z) C (hw z hz) _ (by rwa [List.toFinset_cons] at hC)).2 a
        (mem_insert_self _ _)).1
      rw [erase_insert ha] at hr
      refine Or.inl ?_
      have := (Complex.abs_re_le_norm (gas (w z) (insert a l.toFinset) / gas (w z) l.toFinset - 1)).trans hr
      rw [Complex.sub_re, Complex.one_re, abs_le] at this
      linarith [this.1]

/-- A continuous logarithm of a real function, starting at `0`, stays real. -/
lemma im_eq_zero_of_exp_real {F : ℝ → ℂ} (hF : ContinuousOn F (Set.Icc 0 1)) (h0 : F 0 = 0)
    (hr : ∀ s ∈ Set.Icc (0 : ℝ) 1, (exp (F s)).im = 0) : (F 1).im = 0 := by
  by_contra h
  have hg : ContinuousOn (fun s => (F s).im) (Set.Icc 0 1) := Complex.continuous_im.comp_continuousOn hF
  have hsin : ∀ s ∈ Set.Icc (0 : ℝ) 1, Real.sin (F s).im = 0 := by
    intro s hs
    have := hr s hs
    rw [Complex.exp_im, mul_eq_zero] at this
    exact this.resolve_left (Real.exp_pos _).ne'
  have hpi := Real.pi_pos
  have h00 : (F 0).im = 0 := by rw [h0, Complex.zero_im]
  rcases lt_or_gt_of_ne h with hneg | hpos
  · set v := max (F 1).im (-(π / 2)) with hv
    have hv0 : v < 0 := max_lt hneg (by linarith)
    have hmem : v ∈ Set.Icc ((F 1).im) ((F 0).im) := ⟨le_max_left _ _, by rw [h00]; exact hv0.le⟩
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' zero_le_one hg hmem
    have h1 := hsin s hs
    simp only at hsv
    rw [hsv] at h1
    have h2 : -(π / 2) ≤ v := le_max_right _ _
    have h3 := Real.sin_neg_of_neg_of_neg_pi_lt hv0 (by linarith)
    linarith
  · set v := min (F 1).im (π / 2) with hv
    have hv0 : 0 < v := lt_min hpos (by linarith)
    have hmem : v ∈ Set.Icc ((F 0).im) ((F 1).im) := ⟨by rw [h00]; exact hv0.le, min_le_left _ _⟩
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc zero_le_one hg hmem
    have h1 := hsin s hs
    simp only at hsv
    rw [hsv] at h1
    have h2 : v ≤ π / 2 := min_le_right _ _
    have h3 := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith)
    linarith

lemma psi_im (j a : ℕ) (x : ℝ) : (psi j a x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have hemb : MeasurableEmbedding (fun φ : ℝ => 2 * π - φ) :=
    (MeasurableEquiv.subLeft (2 * π)).measurableEmbedding
  unfold psi
  rw [← integral_conj, ← measurePreserving_refl.integral_comp hemb
    (fun φ => dens (a / j) j a φ * exp (x * xi (a / j) j (circ φ)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
  simp only [map_mul, conj_dens, ← Complex.exp_conj, Complex.conj_ofReal, conj_xi]

theorem zStep_of_polymer (Δ : ℕ) (h : PolymerStep Δ) : ZStep Δ := by
  obtain ⟨c1, hc1, h⟩ := h
  obtain ⟨c2, hc2, hψ⟩ := norm_psi_sub_one_le Δ
  refine ⟨min c1 c2, lt_min hc1 hc2, fun c0 hc0 hc => ?_⟩
  obtain ⟨K, N0, h⟩ := h c0 hc0 (hc.trans (min_le_left _ _))
  obtain ⟨N1, hN1⟩ := bN_large (4 * Δ + 1)
  refine ⟨K + 1 / 10, max N0 N1, fun N hN j a hR G hG hnorm x hx => ?_⟩
  obtain ⟨hbj, -, ha1, haΔ, -, -⟩ := id hR
  have hj : 4 * Δ + 1 ≤ j := by exact_mod_cast hN1 N (le_trans (le_max_right _ _) hN) j hbj
  have haj : 4 * a ≤ j := by omega
  have h1ψ := hψ j a ha1 haΔ haj x (by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans (hc.trans (min_le_right _ _)))
  have hre : 0 < (psi j a x).re := by
    have := (Complex.abs_re_le_norm (psi j a x - 1)).trans h1ψ
    rw [Complex.sub_re, Complex.one_re, abs_le] at this
    linarith [this.1]
  refine ⟨hre, psi_im j a x, ?_⟩
  obtain ⟨g, w, hg, hw, g0, w0, hrep⟩ := h N (le_trans (le_max_left _ _) hN) j a hR G hG hnorm x hx
  set r : ℝ := (j : ℝ) ^ tau0 with hr
  have hr1 : 1 ≤ r := by
    refine Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ j)) ?_
    unfold tau0; positivity
  have hr0 : 0 < r := by linarith
  set l := (univ : Finset (Fin N)).toList with hl
  have hln : l.Nodup := nodup_toList _
  have hlf : l.toFinset = univ := toList_toFinset _
  have hll : l.length = N := by rw [hl, length_toList, card_univ, Fintype.card_fin]
  set F : ℂ → ℂ := fun t => g t + logGas (w t) l with hF
  have hsmall : ∀ t ∈ Metric.closedBall (0 : ℂ) r, Small (w t) univ := fun t ht => (hrep t ht).1
  have hsmall' : ∀ t ∈ Metric.ball (0 : ℂ) r, Small (w t) univ :=
    fun t ht => hsmall t (Metric.ball_subset_closedBall ht)
  have hFd : DiffContOnCl ℂ F (Metric.ball 0 r) := by
    refine ⟨hg.differentiableOn.add
      (differentiableOn_logGas (fun B => (hw B).differentiableOn) hsmall' l hln hlf.subset), ?_⟩
    rw [closure_ball _ hr0.ne']
    have hc : ∀ {f : ℂ → ℂ}, DiffContOnCl ℂ f (Metric.ball 0 r) →
        ContinuousOn f (Metric.closedBall 0 r) := fun hf => by
      have := hf.continuousOn
      rwa [closure_ball _ hr0.ne'] at this
    exact (hc hg).add (continuousOn_logGas (fun B => hc (hw B)) hsmall l hln hlf.subset)
  have hF0 : F 0 = 0 := by rw [hF]; simp [g0, logGas_eq_zero w0]
  have hexp : ∀ t ∈ Metric.closedBall (0 : ℂ) r,
      exp (F t) = What G j a x t ∧ ‖F t‖ ≤ (K + 1 / 10) * N := by
    intro t ht
    obtain ⟨hs, hgt, hW⟩ := hrep t ht
    obtain ⟨e1, e2⟩ := logGas_spec hs l hln hlf.subset
    refine ⟨?_, ?_⟩
    · rw [hW, hF]
      simp only
      rw [Complex.exp_add, e1, hlf]
    · rw [hll] at e2
      refine (norm_add_le _ _).trans ?_
      linarith
  refine ⟨F, hFd, hF0, hexp, ?_⟩
  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2.trans hr1
  have hcont : ContinuousOn (fun s : ℝ => F s) (Set.Icc 0 1) := by
    have := hFd.continuousOn
    rw [closure_ball _ hr0.ne'] at this
    exact this.comp Complex.continuous_ofReal.continuousOn hsub
  have := im_eq_zero_of_exp_real hcont (by rw [Complex.ofReal_zero, hF0]) fun s hs => by
    rw [(hexp _ (hsub s hs)).1, What]
    have e1 : Wc G j a s x = ((Wc G j a s x).re : ℂ) :=
      Complex.ext (by simp) (by simp [Wc_im G j a s x])
    have e2 : psi j a x = ((psi j a x).re : ℂ) := Complex.ext (by simp) (by simp [psi_im j a x])
    rw [e1, e2, ← Complex.ofReal_pow, ← Complex.ofReal_div]
    exact Complex.ofReal_im _
  simpa using this

end

end BoundedDegree.Local
