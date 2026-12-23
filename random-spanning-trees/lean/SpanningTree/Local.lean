module

public import SpanningTree.Exploration
public import SpanningTree.Cuts
public import SpanningTree.Zeta

/-!
# Small costs: the expected number of components at cost level `t`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace SpanningTree

/-! ## The function `phi` -/

lemma measurable_vol_below : Measurable fun q : ℝ × ℝ => volume (below q.1 q.2) := by
  have hR : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ Ioo (0 : ℝ) 1 ∧
      q.2 < q.1.2 * Real.exp (-(q.1.1 * (1 - q.2)))} :=
    (measurableSet_Ioo.preimage measurable_snd).inter
      (measurableSet_lt (f := fun q : (ℝ × ℝ) × ℝ => q.2)
        (g := fun q : (ℝ × ℝ) × ℝ => q.1.2 * Real.exp (-(q.1.1 * (1 - q.2))))
        (by fun_prop) (by fun_prop))
  exact measurable_measure_prodMk_left hR

lemma measurable_fp (x : ℝ) : Measurable (fp x) :=
  (measurable_vol_below.comp (measurable_const.prodMk measurable_id)).ennreal_toReal

/-- `phi x = E (1 / total size)` for the Poisson(`x`) branching process. -/
noncomputable def phi (x : ℝ) : ℝ := ∫ s in Ioo (0 : ℝ) 1, fp x s / s

lemma fp_le {x s : ℝ} (hx : 0 ≤ x) (hs : s ∈ Ioo (0 : ℝ) 1) : fp x s ≤ s := by
  obtain ⟨_, h1, h2, _⟩ := fp_spec hx hs.1 hs.2
  have : Real.exp (-(x * (1 - fp x s))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hx (by linarith)))
  calc fp x s = _ := h2
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left this hs.1.le
    _ = s := mul_one s

/-- A bounded quotient on `(0,1)` is integrable. -/
lemma integrableOn_div {F : ℝ → ℝ} (hF : AEStronglyMeasurable F (volume.restrict (Ioo (0 : ℝ) 1)))
    (h0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ F s) (h1 : ∀ s ∈ Ioo (0 : ℝ) 1, F s ≤ s) :
    IntegrableOn (fun s => F s / s) (Ioo 0 1) := by
  have hm : AEStronglyMeasurable (fun s => F s / s) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simp_rw [div_eq_mul_inv]
    exact hF.mul measurable_inv.aestronglyMeasurable
  refine Integrable.of_bound hm 1 ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h0 s hs) hs.1.le)]
  exact (div_le_one hs.1).2 (h1 s hs)

lemma integrableOn_fp {x : ℝ} (hx : 0 ≤ x) : IntegrableOn (fun s => fp x s / s) (Ioo 0 1) :=
  integrableOn_div (measurable_fp x).aestronglyMeasurable
    (fun _ hs => (fp_spec hx hs.1 hs.2).1.le) (fun _ hs => fp_le hx hs)

lemma phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x :=
  setIntegral_nonneg measurableSet_Ioo fun _ hs =>
    div_nonneg (fp_spec hx hs.1 hs.2).1.le hs.1.le

lemma ofReal_phi {x : ℝ} (hx : 0 ≤ x) : ENNReal.ofReal (phi x) = Phi x := by
  unfold phi Phi
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_fp hx)]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [(fp_spec hx hs.1 hs.2).2.2.2, ← ENNReal.ofReal_mul (by have := hs.1; positivity)]
    congr 1; ring
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs =>
      div_nonneg (fp_spec hx hs.1 hs.2).1.le hs.1.le)

lemma phi_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : phi y ≤ phi x := by
  refine setIntegral_mono_on (integrableOn_fp (hx.trans hxy)) (integrableOn_fp hx)
    measurableSet_Ioo fun s hs => ?_
  refine div_le_div_of_nonneg_right ?_ hs.1.le
  unfold fp
  refine ENNReal.toReal_mono ?_ (measure_mono ?_)
  · rw [(fp_spec hx hs.1 hs.2).2.2.2]; exact ENNReal.ofReal_ne_top
  · rintro u ⟨hu, h⟩
    refine ⟨hu, h.trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hs.1.le)⟩
    have : 0 ≤ 1 - u := by linarith [hu.2]
    nlinarith

lemma phi_antitoneOn : AntitoneOn phi (Ici 0) := fun _ hx _ _ h => phi_anti hx h

lemma aemeasurable_phi : AEMeasurable phi (volume.restrict (Ioi (0 : ℝ))) :=
  (aemeasurable_restrict_of_antitoneOn measurableSet_Ici phi_antitoneOn).mono_measure
    (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)

lemma integrableOn_phi : IntegrableOn phi (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), phi x = zeta3 := by
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] phi :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => phi_nonneg (le_of_lt hx))
  have h1 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (phi x) = ENNReal.ofReal zeta3 := by
    rw [← lintegral_Phi]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x hx => ofReal_phi (le_of_lt hx)
  have hz : 0 ≤ zeta3 := tsum_nonneg fun k => by positivity
  constructor
  · refine ⟨aemeasurable_phi.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0, h1]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 aemeasurable_phi.aestronglyMeasurable, h1,
      ENNReal.toReal_ofReal hz]

lemma phi_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable phi volume a b := by
  refine AntitoneOn.intervalIntegrable (phi_antitoneOn.mono ?_)
  intro x hx; exact (le_min ha hb).trans hx.1

lemma integral_phi_le {X : ℝ} (hX : 0 ≤ X) : ∫ x in (0 : ℝ)..X, phi x ≤ zeta3 := by
  rw [← integrableOn_phi.2, intervalIntegral.integral_of_le hX]
  exact setIntegral_mono_set integrableOn_phi.1
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => phi_nonneg (le_of_lt hx)))
    (ae_of_all _ fun _ h => Ioc_subset_Ioi_self h)

lemma tendsto_integral_phi : Tendsto (fun X => ∫ x in (0 : ℝ)..X, phi x) atTop (𝓝 zeta3) := by
  rw [← integrableOn_phi.2]
  exact intervalIntegral_tendsto_integral_Ioi 0 integrableOn_phi.1 tendsto_id

/-! ## Reciprocal component sizes -/

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] {M : MGraph V E}

lemma integral_pow_pred {c : ℕ} (hc : 1 ≤ c) :
    IntegrableOn (fun s : ℝ => s ^ (c - 1)) (Ioo 0 1) ∧
      ∫ s in Ioo (0 : ℝ) 1, s ^ (c - 1) = 1 / (c : ℝ) := by
  constructor
  · exact ((continuous_pow _).integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    have : ((c - 1 : ℕ) : ℝ) + 1 = c := by
      have : c - 1 + 1 = c := by omega
      exact_mod_cast this
    rw [this]; simp

lemma card_cl_pos (S : Finset E) (v : V) : 1 ≤ (M.cl S {v}).card :=
  Finset.card_pos.2 ⟨v, subset_cl S _ (Finset.mem_singleton_self v)⟩

lemma Ex_recip (t : ℝ) (v : V) :
    IntegrableOn (fun s => M.gf t s Finset.univ {v} / s) (Ioo 0 1) ∧
      Ex t (fun S => 1 / ((M.cl S {v}).card : ℝ))
        = ∫ s in Ioo (0 : ℝ) 1, M.gf t s Finset.univ {v} / s := by
  have h1 : ∀ s ∈ Ioo (0 : ℝ) 1, Ex t (fun S => s ^ ((M.cl S {v}).card - 1))
      = M.gf t s Finset.univ {v} / s := by
    intro s hs
    rw [eq_div_iff hs.1.ne', mul_comm, ← Ex_mul]
    unfold gf
    congr 1; funext S
    rw [Finset.inter_univ, ← pow_succ']
    have := card_cl_pos (M := M) S v
    congr 1; omega
  have h2 : IntegrableOn (fun s => Ex t (fun S => s ^ ((M.cl S {v}).card - 1))) (Ioo 0 1) := by
    unfold Ex
    exact integrable_finsetSum _ fun S _ => (integral_pow_pred (card_cl_pos S v)).1.const_mul _
  refine ⟨h2.congr_fun h1 measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo h1]
  unfold Ex
  rw [integral_finsetSum _ fun S _ => (integral_pow_pred (card_cl_pos S v)).1.const_mul _]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_const_mul, (integral_pow_pred (card_cl_pos S v)).2]

lemma recip_upper (hM : M.Simple) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {J : ℕ} (hJ : 1 ≤ J)
    {F : ℝ → V → ℝ} (hF0 : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v, 0 ≤ F s v)
    (hF1 : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v, F s v ≤ 1)
    (hF : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v,
      s * Real.exp (-M.ows (fun w => t * (1 - F s w)) Finset.univ {v}) ≤ F s v)
    (v : V) (hI : IntegrableOn (fun s => F s v / s) (Ioo 0 1)) :
    Ex t (fun S => 1 / ((M.cl S {v}).card : ℝ))
      ≤ (∫ s in Ioo (0 : ℝ) 1, F s v / s) + 1 / J + J * (Real.exp (2 * t * J) - 1) := by
  obtain ⟨g1, g2⟩ := Ex_recip (M := M) t v
  obtain ⟨p1, p2⟩ := integral_pow_pred hJ
  have hc : IntegrableOn (fun _ : ℝ => (J : ℝ) * (Real.exp (2 * t * J) - 1)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  have e1 : (∫ s in Ioo (0 : ℝ) 1, F s v / s) + 1 / J + J * (Real.exp (2 * t * J) - 1)
      = ∫ s in Ioo (0 : ℝ) 1, (F s v / s + s ^ (J - 1) + J * (Real.exp (2 * t * J) - 1)) := by
    have a1 := integral_add (hI.add p1) hc
    have a2 := integral_add hI p1
    simp only [Pi.add_apply] at a1
    rw [a1, a2, p2]
    simp
  rw [g2, e1]
  refine setIntegral_mono_on g1 ((hI.add p1).add hc) measurableSet_Ioo fun s hs => ?_
  have h3 := gf_upper hM h0 h1 hs.1.le hs.2.le (hF0 s hs) (hF1 s hs) (hF s hs) J _
    Finset.univ {v} rfl (fun e he => absurd (Finset.mem_univ e) he) (Finset.singleton_nonempty v)
    (by simpa using hJ)
  have h4 := hF s hs v
  have h5 : 0 ≤ Real.exp (2 * t * J) - 1 := by
    have := Real.add_one_le_exp (2 * t * J)
    have : 0 ≤ 2 * t * J := by positivity
    linarith
  rw [Finset.card_singleton, pow_one] at h3
  have h6 : s * (Real.exp (2 * t * J) - 1) * ((J : ℝ) - (1 : ℕ))
      ≤ s * (J * (Real.exp (2 * t * J) - 1)) := by
    push_cast; nlinarith [mul_nonneg hs.1.le h5]
  have h7 : s ^ J = s * s ^ (J - 1) := by rw [← pow_succ']; congr 1; omega
  rw [div_le_iff₀ hs.1]
  have h8 : (F s v / s + s ^ (J - 1) + J * (Real.exp (2 * t * J) - 1)) * s
      = F s v + s * s ^ (J - 1) + s * (J * (Real.exp (2 * t * J) - 1)) := by
    have := hs.1.ne'; field_simp
  rw [h8]; linarith

lemma recip_lower {t τ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hτ0 : 0 ≤ τ) (hτ : Real.exp (-τ) ≤ 1 - t)
    {F : ℝ → V → ℝ} (hF0 : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v, 0 ≤ F s v)
    (hF1 : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v, F s v ≤ 1)
    (hF : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v,
      F s v ≤ s * Real.exp (-M.ows (fun w => τ * (1 - F s w)) Finset.univ {v}))
    (v : V) (hI : IntegrableOn (fun s => F s v / s) (Ioo 0 1)) :
    (∫ s in Ioo (0 : ℝ) 1, F s v / s) ≤ Ex t (fun S => 1 / ((M.cl S {v}).card : ℝ)) := by
  obtain ⟨g1, g2⟩ := Ex_recip (M := M) t v
  rw [g2]
  refine setIntegral_mono_on hI g1 measurableSet_Ioo fun s hs => ?_
  have h3 := gf_lower h0 h1 hs.1.le hτ0 hτ (hF0 s hs) (hF1 s hs) (hF s hs) _
    Finset.univ {v} rfl (fun e he => absurd (Finset.mem_univ e) he)
  rw [Finset.card_singleton, pow_one] at h3
  exact div_le_div_of_nonneg_right ((hF s hs v).trans h3) hs.1.le

lemma Ex_cc (t : ℝ) : Ex t (fun S => (M.cc S : ℝ))
    = ∑ v, Ex t (fun S => 1 / ((M.cl S {v}).card : ℝ)) := by
  rw [← Ex_sum]; congr 1; funext S; exact cc_eq_sum S

/-- Degree of a vertex. -/
noncomputable def deg (M : MGraph V E) (v : V) : ℕ := (Finset.univ.filter (M.Crosses {v})).card

lemma ows_const (a : ℝ) (v : V) : M.ows (fun _ => a) Finset.univ {v} = M.deg v * a := by
  unfold ows deg
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold ow Crosses
  split_ifs <;> first | rfl | tauto

/-- Upper bound for the number of components, for minimum degree at least `d`. -/
lemma cc_upper (hM : M.Simple) {d : ℕ} (hd : ∀ v, d ≤ M.deg v) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    {J : ℕ} (hJ : 1 ≤ J) :
    Ex t (fun S => (M.cc S : ℝ))
      ≤ Fintype.card V * (phi (d * t) + 1 / J + J * (Real.exp (2 * t * J) - 1)) := by
  have hx : 0 ≤ (d : ℝ) * t := by positivity
  rw [Ex_cc, ← Finset.card_univ, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
  refine recip_upper hM h0 h1 hJ (F := fun s _ => fp (d * t) s)
    (fun s hs _ => (fp_spec hx hs.1 hs.2).1.le) (fun s hs _ => (fp_spec hx hs.1 hs.2).2.1.le)
    (fun s hs v => ?_) v (integrableOn_fp hx)
  obtain ⟨_, a1, a2, _⟩ := fp_spec hx hs.1 hs.2
  rw [ows_const]
  conv_rhs => rw [a2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hs.1.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hd v)) h0)
    (by linarith)

/-- Lower bound for the number of components, for maximum degree at most `D`. -/
lemma cc_lower {D : ℕ} (hD : ∀ v, M.deg v ≤ D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Fintype.card V * phi (D * (t / (1 - t))) ≤ Ex t (fun S => (M.cc S : ℝ)) := by
  have h1t : 0 < 1 - t := by linarith
  have hτ0 : 0 ≤ t / (1 - t) := div_nonneg h0 h1t.le
  have hx : 0 ≤ (D : ℝ) * (t / (1 - t)) := by positivity
  have hτ : Real.exp (-(t / (1 - t))) ≤ 1 - t := by
    rw [Real.exp_neg]
    refine inv_le_of_inv_le₀ h1t ?_
    have := Real.add_one_le_exp (t / (1 - t))
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  rw [Ex_cc, ← Finset.card_univ, ← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun v _ => ?_
  refine recip_lower h0 h1.le hτ0 hτ (F := fun s _ => fp (D * (t / (1 - t))) s)
    (fun s hs _ => (fp_spec hx hs.1 hs.2).1.le) (fun s hs _ => (fp_spec hx hs.1 hs.2).2.1.le)
    (fun s hs v => ?_) v (integrableOn_fp hx)
  obtain ⟨_, a1, a2, _⟩ := fp_spec hx hs.1 hs.2
  rw [ows_const]
  conv_lhs => rw [a2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hs.1.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hD v)) hτ0)
    (by linarith)

end MGraph
end SpanningTree
