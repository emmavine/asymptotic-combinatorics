module

public import SpanningTree.Branching
public import SpanningTree.Bridge
public import SpanningTree.Asymptotic

/-!
# Small costs and the branching process with types
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal

namespace SpanningTree

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-! ## Reciprocal of the total size -/

lemma one_le_totalSize (o : V) (ξ : List (V × ℕ) → V → ℕ) : 1 ≤ totalSize G o ξ :=
  Set.one_le_encard_iff_nonempty.2 ⟨[], trivial⟩

lemma pw_le_self {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {n : ℕ∞} (hn : 1 ≤ n) : pw s n ≤ s := by
  unfold pw; split_ifs with h
  · exact h0
  · have : 1 ≤ n.toNat := by
      rw [← ENat.coe_toNat h] at hn; exact_mod_cast hn
    simpa using pow_le_pow_of_le_one h0 h1 this

lemma recip_eq {n : ℕ∞} (hn : 1 ≤ n) :
    ((n : ℝ≥0∞)⁻¹).toReal = ∫ s in Ioo (0 : ℝ) 1, pw s n / s := by
  by_cases h : n = ⊤
  · simp [h, pw]
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 h
    have hk : 1 ≤ k := by exact_mod_cast hn
    have h1 := (MGraph.integral_pow_pred hk).2
    have h2 : ∀ s ∈ Ioo (0 : ℝ) 1, pw s (k : ℕ∞) / s = s ^ (k - 1) := by
      intro s hs
      have hs0 : s ≠ 0 := hs.1.ne'
      simp only [pw, ENat.coe_ne_top, if_false, ENat.toNat_coe]
      rw [div_eq_iff hs0, ← pow_succ]; congr 1; omega
    rw [setIntegral_congr_fun measurableSet_Ioo h2, h1]
    simp

lemma measurable_pw_div : Measurable fun q : ℕ∞ × ℝ => pw q.2 q.1 / q.2 := by
  refine measurable_from_prod_countable_right fun n => ?_
  unfold pw
  by_cases h : n = ⊤
  · simp [h]
  · simp only [h, if_false]; fun_prop

lemma integral_recip (m : ℝ≥0) (o : V) :
    ∫ ξ, ((totalSize G o ξ : ℝ≥0∞)⁻¹).toReal ∂(childLaw V m)
      = ∫ s in Ioo (0 : ℝ) 1, genF G m s o / s := by
  simp_rw [recip_eq (one_le_totalSize o _)]
  rw [integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    exact integral_div s fun ξ => pw s (totalSize G o ξ)
  · have hm : Measurable fun q : (List (V × ℕ) → V → ℕ) × ℝ => pw q.2 (totalSize G o q.1) / q.2 :=
      measurable_pw_div.comp (((measurable_totalSize G o).comp measurable_fst).prodMk measurable_snd)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    have : ∀ᵐ q ∂((childLaw V m).prod (volume.restrict (Ioo (0 : ℝ) 1))), q.2 ∈ Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [this] with q hq
    change ‖pw q.2 (totalSize G o q.1) / q.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pw_nonneg hq.1.le _) hq.1.le),
      div_le_one hq.1]
    exact pw_le_self hq.1.le hq.2.le (one_le_totalSize o _)

lemma genF_le_self (m : ℝ≥0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (o : V) : genF G m s o ≤ s := by
  have : genF G m s o ≤ ∫ _, s ∂(childLaw V m) :=
    integral_mono (integrable_pw_size G m h0 h1 o) (integrable_const s)
      fun ξ => pw_le_self h0 h1 (one_le_totalSize o ξ)
  simpa using this

lemma integrable_genF (m : ℝ≥0) (o : V) : IntegrableOn (fun s => genF G m s o / s) (Ioo 0 1) := by
  have hmono : MonotoneOn (fun s => genF G m s o) (Icc 0 1) := by
    intro a ha b hb hab
    refine integral_mono (integrable_pw_size G m ha.1 ha.2 o) (integrable_pw_size G m hb.1 hb.2 o)
      fun ξ => ?_
    dsimp only
    unfold pw; split_ifs
    · exact le_rfl
    · exact pow_le_pow_left₀ ha.1 hab _
  refine integrableOn_div ?_ (fun s hs => genF_nonneg G m hs.1.le o)
    (fun s hs => genF_le_self m hs.1.le hs.2.le o)
  exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Icc hmono).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).aestronglyMeasurable

/-! ## The function `x ↦ meanRecip G d x` -/

lemma meanRecip_eq (d : ℕ) (x : ℝ) : meanRecip G d x
    = (∑ o : V, ∫ s in Ioo (0 : ℝ) 1, genF G (x / d).toNNReal s o / s) / Fintype.card V := by
  unfold meanRecip; simp_rw [integral_recip]

lemma meanRecip_nonneg (d : ℕ) (x : ℝ) : 0 ≤ meanRecip G d x := by
  unfold meanRecip
  exact div_nonneg (Finset.sum_nonneg fun o _ => integral_nonneg fun ξ => ENNReal.toReal_nonneg)
    (Nat.cast_nonneg _)

lemma genF_anti {m m' : ℝ≥0} (h : m ≤ m') {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (o : V) :
    genF G m' s o ≤ genF G m s o := by
  refine comparison G hs.1.le hs.2 (y := m) m.2 (genF_le_one G m' hs.1.le hs.2.le)
    (fun v => (genF_le_self m hs.1.le hs.2.le v).trans_lt hs.2) (fun v => ?_)
    (fun v => (genF_eq G m hs.1.le hs.2.le v).ge) o
  conv_lhs => rw [genF_eq G m' hs.1.le hs.2.le v]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hs.1.le
  refine mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) (Finset.sum_nonneg fun w _ => ?_)
  split_ifs
  · exact sub_nonneg.2 (genF_le_one G m' hs.1.le hs.2.le w)
  · exact le_rfl

lemma meanRecip_anti (d : ℕ) {x y : ℝ} (h : x ≤ y) : meanRecip G d y ≤ meanRecip G d x := by
  rw [meanRecip_eq, meanRecip_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun o _ => ?_) (Nat.cast_nonneg _)
  refine setIntegral_mono_on (integrable_genF _ o) (integrable_genF _ o) measurableSet_Ioo
    fun s hs => div_le_div_of_nonneg_right (genF_anti (Real.toNNReal_le_toNNReal ?_) hs o) hs.1.le
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

lemma sum_adj_const (v : V) (a : ℝ) :
    ∑ w, (if G.Adj v w then a else 0) = G.degree v * a := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 3; ext w; simp

lemma genF_le_fp {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ G.minDegree) {x : ℝ} (hx : 0 ≤ x) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (o : V) : genF G (x / d).toNNReal s o ≤ fp x s := by
  obtain ⟨f0, f1, f2, _⟩ := fp_spec hx hs.1 hs.2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  refine comparison G hs.1.le hs.2 (y := x / d) (by positivity) (W := fun _ => fp x s)
    (genF_le_one G _ hs.1.le hs.2.le) (fun _ => f1) (fun v => ?_) (fun v => ?_) o
  · have := genF_eq G (x / d).toNNReal hs.1.le hs.2.le v
    rw [Real.coe_toNNReal _ (by positivity)] at this
    exact this.le
  · conv_rhs => rw [f2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hs.1.le
    rw [sum_adj_const, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have : (d : ℝ) ≤ G.degree v := by exact_mod_cast hd.trans (G.minDegree_le_degree v)
    calc x = x / d * d := by field_simp
      _ ≤ x / d * G.degree v := mul_le_mul_of_nonneg_left this (by positivity)

lemma meanRecip_le_phi [Nonempty V] {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ G.minDegree) {x : ℝ}
    (hx : 0 ≤ x) : meanRecip G d x ≤ phi x := by
  rw [meanRecip_eq, div_le_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm, ← Finset.card_univ,
    ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun o _ => ?_
  exact setIntegral_mono_on (integrable_genF _ o) (integrableOn_fp hx) measurableSet_Ioo
    fun s hs => div_le_div_of_nonneg_right (genF_le_fp hd1 hd hx hs o) hs.1.le

lemma meanRecip_ii (d : ℕ) (a b : ℝ) : IntervalIntegrable (meanRecip G d) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => meanRecip_anti d h

lemma meanRecip_integrable [Nonempty V] {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ G.minDegree) :
    IntegrableOn (meanRecip G d) (Ioi 0) := by
  have hanti : Antitone (meanRecip G d) := fun _ _ h => meanRecip_anti d h
  refine Integrable.mono' integrableOn_phi.1 hanti.measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (meanRecip_nonneg d x)]
  exact meanRecip_le_phi hd1 hd (le_of_lt hx)

/-- `A(G,d)` and its truncation: `0 ≤ A - ∫₀^X ≤ ζ(3) - ∫₀^X phi`, and `A ≤ ζ(3)`. -/
lemma localConstant_bounds [Nonempty V] {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ G.minDegree) {X : ℝ}
    (hX : 0 ≤ X) :
    (∫ x in (0 : ℝ)..X, meanRecip G d x) ≤ localConstant G d ∧
    localConstant G d ≤ (∫ x in (0 : ℝ)..X, meanRecip G d x) + (zeta3 - ∫ x in (0 : ℝ)..X, phi x) ∧
    0 ≤ localConstant G d ∧ localConstant G d ≤ zeta3 := by
  have hI := meanRecip_integrable hd1 hd
  have hP := integrableOn_phi
  have s1 : ∀ f : ℝ → ℝ, IntegrableOn f (Ioi 0) →
      ∫ x in Ioi (0 : ℝ), f x = (∫ x in (0 : ℝ)..X, f x) + ∫ x in Ioi X, f x := by
    intro f hf
    have hdisj : Disjoint (Ioc (0 : ℝ) X) (Ioi X) :=
      Set.disjoint_left.2 fun a h h' => not_lt.2 h.2 h'
    rw [intervalIntegral.integral_of_le hX, ← setIntegral_union hdisj measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self)
      (hf.mono_set (Ioi_subset_Ioi hX)), Ioc_union_Ioi_eq_Ioi hX]
  have h1 := s1 _ hI
  have h2 := s1 _ hP.1
  rw [hP.2] at h2
  have h3 : 0 ≤ ∫ x in Ioi X, meanRecip G d x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => meanRecip_nonneg d x
  have h4 : ∫ x in Ioi X, meanRecip G d x ≤ ∫ x in Ioi X, phi x :=
    setIntegral_mono_on (hI.mono_set (Ioi_subset_Ioi hX)) (hP.1.mono_set (Ioi_subset_Ioi hX))
      measurableSet_Ioi fun x hx => meanRecip_le_phi hd1 hd (hX.trans (le_of_lt hx))
  have h5 : localConstant G d ≤ zeta3 := by
    rw [← hP.2]
    exact setIntegral_mono_on hI hP.1 measurableSet_Ioi
      fun x hx => meanRecip_le_phi hd1 hd (le_of_lt hx)
  have h6 : 0 ≤ localConstant G d :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => meanRecip_nonneg d x
  unfold localConstant at *
  exact ⟨by linarith, by linarith, h6, h5⟩

/-! ## Number of components -/

lemma ows_ofGraph (a : V → ℝ) (v : V) :
    (ofGraph G).ows a Finset.univ {v} = ∑ w, if G.Adj v w then a w else 0 := by
  unfold MGraph.ows
  have h1 : ∑ e, (ofGraph G).ow a {v} e
      = ∑ e ∈ Finset.univ.filter ((ofGraph G).Crosses {v}), (ofGraph G).ow a {v} e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold MGraph.ow MGraph.Crosses
    split_ifs <;> first | rfl | tauto
  rw [h1, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun w hw => (⟨s(v, w), (Finset.mem_filter.1 hw).2⟩ : G.edgeSet))
    (fun w hw => ?_) (fun w _ w' _ h => ?_) (fun e he => ?_) (fun w hw => ?_)
  · have hvw := (Finset.mem_filter.1 hw).2
    have h2 := ofGraph_mk (G := G) ⟨s(v, w), hvw⟩
    have h3 : v ≠ w := hvw.ne
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [MGraph.Crosses, Finset.mem_singleton]
    rcases Sym2.eq_iff.1 h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h4, h5]; exact fun h => h3 (h.1 rfl).symm
    · rw [h4, h5]; exact fun h => h3 (h.2 rfl).symm
  · have : s(v, w) = s(v, w') := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 this with h | h
    · exact h.2
    · exact h.2.trans h.1
  · have h2 := (Finset.mem_filter.1 he).2
    simp only [MGraph.Crosses, Finset.mem_singleton] at h2
    have h3 := ofGraph_adj e
    have h4 := ofGraph_mk e
    by_cases h5 : (ofGraph G).src e = v
    · refine ⟨(ofGraph G).tgt e, Finset.mem_filter.2 ⟨Finset.mem_univ _, h5 ▸ h3⟩, Subtype.ext ?_⟩
      exact (show s(v, (ofGraph G).tgt e) = s((ofGraph G).src e, (ofGraph G).tgt e) by
        rw [h5]).trans h4
    · have h6 : (ofGraph G).tgt e = v := by
        by_contra h; exact h2 ⟨fun h' => absurd h' h5, fun h' => absurd h' h⟩
      refine ⟨(ofGraph G).src e, Finset.mem_filter.2 ⟨Finset.mem_univ _, h6 ▸ h3.symm⟩,
        Subtype.ext ?_⟩
      exact (show s(v, (ofGraph G).src e) = s((ofGraph G).src e, (ofGraph G).tgt e) by
        rw [h6]; exact Sym2.eq_swap).trans h4
  · have hvw := (Finset.mem_filter.1 hw).2
    refine (MGraph.ow_of_leads ⟨?_, ?_⟩).symm
    · simpa using hvw.ne'
    · have h2 := ofGraph_mk (G := G) ⟨s(v, w), hvw⟩
      rcases Sym2.eq_iff.1 h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact Or.inl ⟨by simp [h4], h5⟩
      · exact Or.inr ⟨by simp [h5], h4⟩

lemma sum_recip_eq [Nonempty V] {d : ℕ} (hd1 : 1 ≤ d) (t : ℝ) :
    ∑ v, ∫ s in Ioo (0 : ℝ) 1, genF G t.toNNReal s v / s
      = Fintype.card V * meanRecip G d (d * t) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [meanRecip_eq, mul_div_cancel_left₀ _ hd0]
  field_simp

lemma cc_upper_typed [Nonempty V] {d : ℕ} (hd1 : 1 ≤ d) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    {J : ℕ} (hJ : 1 ≤ J) :
    Ex t (fun S => ((ofGraph G).cc S : ℝ))
      ≤ Fintype.card V * (meanRecip G d (d * t) + (1 / J + J * (Real.exp (2 * t * J) - 1))) := by
  rw [MGraph.Ex_cc, mul_add, ← sum_recip_eq hd1, ← Finset.card_univ, ← nsmul_eq_mul (Finset.card _),
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← add_assoc]
  refine MGraph.recip_upper ofGraph_simple h0 h1 hJ (F := fun s v => genF G t.toNNReal s v)
    (fun s hs v => genF_nonneg G _ hs.1.le v) (fun s hs v => genF_le_one G _ hs.1.le hs.2.le v)
    (fun s hs v => ?_) v (integrable_genF _ v)
  rw [ows_ofGraph, genF_eq G t.toNNReal hs.1.le hs.2.le v, Real.coe_toNNReal _ h0, Finset.mul_sum]
  refine le_of_eq ?_
  congr 3
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

lemma cc_lower_typed [Nonempty V] {d : ℕ} (hd1 : 1 ≤ d) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Fintype.card V * meanRecip G d (d * (t / (1 - t)))
      ≤ Ex t (fun S => ((ofGraph G).cc S : ℝ)) := by
  have h1t : 0 < 1 - t := by linarith
  have hτ0 : 0 ≤ t / (1 - t) := div_nonneg h0 h1t.le
  have hτ : Real.exp (-(t / (1 - t))) ≤ 1 - t := by
    rw [Real.exp_neg]
    refine inv_le_of_inv_le₀ h1t ?_
    have := Real.add_one_le_exp (t / (1 - t))
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  rw [MGraph.Ex_cc, ← sum_recip_eq hd1]
  refine Finset.sum_le_sum fun v _ => ?_
  refine MGraph.recip_lower h0 h1.le hτ0 hτ (F := fun s v => genF G (t / (1 - t)).toNNReal s v)
    (fun s hs v => genF_nonneg G _ hs.1.le v) (fun s hs v => genF_le_one G _ hs.1.le hs.2.le v)
    (fun s hs v => ?_) v (integrable_genF _ v)
  rw [ows_ofGraph]
  conv_lhs => rw [genF_eq G _ hs.1.le hs.2.le v, Real.coe_toNNReal _ hτ0, Finset.mul_sum]
  refine le_of_eq ?_
  congr 3
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

/-- Error of the mean of the truncated cost. -/
noncomputable def err2 (p d : ℕ) : ℝ :=
  err1 p d + uu p d * zeta3 + (zeta3 - ∫ x in (0 : ℝ)..(d * uu p d), phi x)

/-- The mean of the truncated cost is `(n/d) A(G,d)` up to a small error. -/
lemma small_typed [Nonempty V] {p d : ℕ} (hg : Good p d) (hd : d ≤ G.minDegree) :
    |(∫ t in (0 : ℝ)..uu p d, Ex t fun S => ((ofGraph G).cc S : ℝ))
      - (Fintype.card V : ℝ) / d * localConstant G d| ≤ Fintype.card V / d * err2 p d := by
  have hd1 := hg.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hu := uu_nonneg p d
  have hu1 := hg.2.1
  set u := uu p d with hudef
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hanti : Antitone (meanRecip G d) := fun _ _ h => meanRecip_anti d h
  obtain ⟨b1, b2, b3, b4⟩ := localConstant_bounds hd1 hd (X := d * u) (by positivity)
  set P := ∫ x in (0 : ℝ)..(d * u), meanRecip G d x with hP
  have hZ : ∫ x in (0 : ℝ)..(d * u), phi x ≤ zeta3 := integral_phi_le (by positivity)
  have he1 := err1_nonneg p d
  have hz := zeta3_nonneg'
  rw [abs_le]
  constructor
  · -- lower bound
    have h1u : 0 < 1 - u := by linarith
    set c : ℝ := d / (1 - u) with hc
    have hc0 : 0 < c := by positivity
    have hii : IntervalIntegrable (fun t => meanRecip G d (c * t)) volume 0 u :=
      Antitone.intervalIntegrable fun a b h => hanti (mul_le_mul_of_nonneg_left h hc0.le)
    have h1 : ∀ t ∈ Icc (0 : ℝ) u, n * meanRecip G d (c * t)
        ≤ Ex t (fun S => ((ofGraph G).cc S : ℝ)) := by
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      refine le_trans (mul_le_mul_of_nonneg_left (hanti ?_) hn0)
        (cc_lower_typed hd1 ht.1 (by linarith [ht.2]))
      rw [hc, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left ht.1 h1u (by linarith [ht.2])) hd0.le
    have h2 := intervalIntegral.integral_mono_on hu (hii.const_mul n) (MGraph.ii _ 0 u) h1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hc0.ne',
      mul_zero, smul_eq_mul] at h2
    have hle : (d : ℝ) * u ≤ c * u := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ h1u).2 (by nlinarith)) hu
    have h3 : P ≤ ∫ x in (0 : ℝ)..(c * u), meanRecip G d x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (meanRecip_ii d 0 (d * u))
        (meanRecip_ii d (d * u) (c * u))]
      have := intervalIntegral.integral_nonneg (μ := volume) (f := meanRecip G d) hle
        fun x _ => meanRecip_nonneg d x
      linarith
    have h4 : c⁻¹ = (1 - u) / d := by rw [hc, inv_div]
    rw [h4] at h2
    have h5 : n / d * ((1 - u) * P) ≤ n * ((1 - u) / d * ∫ x in (0 : ℝ)..(c * u), meanRecip G d x) := by
      calc n / d * ((1 - u) * P) = n * ((1 - u) / d * P) := by ring
        _ ≤ _ := by gcongr
    have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg (by positivity) fun x _ => meanRecip_nonneg d x
    have h6 : localConstant G d - err2 p d ≤ (1 - u) * P := by
      have : u * P ≤ u * zeta3 := mul_le_mul_of_nonneg_left (b1.trans b4) hu
      unfold err2; rw [← hudef]; nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ n / d by positivity)
    nlinarith
  · -- upper bound
    set A : ℝ := 1 / JJ d + JJ d * (Real.exp (2 * u * JJ d) - 1) with hA
    have hii : IntervalIntegrable (fun t => meanRecip G d (d * t)) volume 0 u :=
      Antitone.intervalIntegrable fun a b h => hanti (mul_le_mul_of_nonneg_left h hd0.le)
    have h1 : ∀ t ∈ Icc (0 : ℝ) u, Ex t (fun S => ((ofGraph G).cc S : ℝ))
        ≤ n * (meanRecip G d (d * t) + A) := by
      intro t ht
      refine (cc_upper_typed hd1 ht.1 (ht.2.trans hu1.le) (JJ_pos d)).trans
        (mul_le_mul_of_nonneg_left ?_ hn0)
      refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
      refine sub_le_sub_right (Real.exp_le_exp.2 ?_) _
      exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (Nat.cast_nonneg _)
    have h2 := intervalIntegral.integral_mono_on hu (MGraph.ii _ 0 u)
      ((hii.add intervalIntegrable_const).const_mul _) h1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hii
      intervalIntegrable_const, intervalIntegral.integral_comp_mul_left _ hd0.ne',
      intervalIntegral.integral_const, mul_zero, smul_eq_mul, smul_eq_mul, sub_zero] at h2
    have h3 : n * ((d : ℝ)⁻¹ * P + u * A) = n / d * (P + err1 p d) := by
      unfold err1; rw [← hudef, ← hA]; field_simp
    rw [h3] at h2
    have h4 : P + err1 p d ≤ localConstant G d + err2 p d := by
      have : 0 ≤ u * zeta3 := by positivity
      unfold err2; rw [← hudef]; linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ n / d by positivity)
    nlinarith

lemma tendsto_err2 {p : ℕ} (hp : 1 ≤ p) : Tendsto (err2 p) atTop (𝓝 0) := by
  have h1 := (tendsto_integral_phi.comp (tendsto_mul_uu hp)).const_sub zeta3
  have h := ((tendsto_err1 p).add ((tendsto_uu p).mul_const zeta3)).add h1
  simp only [zero_mul, add_zero, sub_self] at h
  exact h

end SpanningTree
