module

public import HyperTours.Prob.Explore
public import HyperTours.Prob.Cond
public import HyperTours.Prob.EdgeSums
public import HyperTours.Prob.Level

/-!
# Lemma 6.1, the local rule
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace HyperTours

open Tours Cyc Rule

/-! ## The law of the weights -/

/-- The law of `E^{1/s}`. -/
noncomputable def rhoS (s : ℝ) : Measure ℝ := (expMeasure 1).map fun y => (max y 0) ^ (1 / s)

lemma measurable_pw (s c : ℝ) : Measurable fun y : ℝ => (c * max y 0) ^ (1 / s) :=
  ((measurable_id.max measurable_const).const_mul _).pow_const _

lemma measurable_pw1 (s : ℝ) : Measurable fun y : ℝ => (max y 0) ^ (1 / s) :=
  (measurable_id.max measurable_const).pow_const _

instance (s : ℝ) : IsProbabilityMeasure (rhoS s) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pw1 s).aemeasurable).2 inferInstance

lemma rsc_eq (s : ℝ) (d : ℕ) :
    rsc s (rhoS s) d = (expMeasure 1).map fun y => ((d:ℝ) * max y 0) ^ (1 / s) := by
  unfold rsc rhoS
  rw [Measure.map_map (measurable_scale s d) (measurable_pw1 s)]
  congr 1
  funext y
  simp only [Function.comp]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (le_max_right _ _)]

instance (s : ℝ) (d : ℕ) : IsProbabilityMeasure (rsc s (rhoS s) d) := by
  rw [rsc_eq]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pw s _).aemeasurable).2 inferInstance

lemma rsc_nonneg (s : ℝ) (d : ℕ) : ∀ᵐ x ∂rsc s (rhoS s) d, 0 ≤ x := by
  rw [rsc_eq]
  refine (ae_map_iff (measurable_pw s _).aemeasurable (measurableSet_le measurable_const
    measurable_id)).2 (ae_of_all _ fun y => ?_)
  exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) _

lemma pw_le_iff {s c t y : ℝ} (hs : 0 < s) (hc : 0 < c) (ht : 0 ≤ t) :
    (c * max y 0) ^ (1 / s) ≤ t ↔ y ≤ t ^ s / c := by
  have h0 : 0 ≤ c * max y 0 := mul_nonneg hc.le (le_max_right _ _)
  have hts : 0 ≤ t ^ s := Real.rpow_nonneg ht _
  rw [one_div, Real.rpow_inv_le_iff_of_pos h0 ht hs, le_div_iff₀ hc, mul_comm y]
  constructor
  · intro h
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le).trans h
  · intro h
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
    exact max_le h hts

lemma rsc_Iic {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) {d : ℕ} (hd : 0 < d) :
    (d:ℝ) * (rsc s (rhoS s) d).real (Set.Iic t) ≤ t ^ s := by
  have hd0 : (0:ℝ) < d := Nat.cast_pos.2 hd
  have hx : 0 ≤ t ^ s / d := div_nonneg (Real.rpow_nonneg ht _) hd0.le
  have h : (rsc s (rhoS s) d).real (Set.Iic t) = (expMeasure 1).real (Set.Iic (t ^ s / d)) := by
    rw [rsc_eq, measureReal_def, Measure.map_apply (measurable_pw s _) measurableSet_Iic]
    congr 2
    ext y
    exact pw_le_iff hs hd0 ht
  rw [h, expMeasure_real_Iic hx]
  have h1 := Real.add_one_le_exp (-(t ^ s / d))
  have h2 := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(t ^ s / d)) ≤ t ^ s / d by linarith)
    hd0.le
  rwa [mul_div_cancel₀ _ hd0.ne'] at h2

lemma isCostLaw_rhoS {s : ℝ} (hs : 0 < s) : IsCostLaw s (rhoS s) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · unfold rhoS
    rw [Measure.map_apply (measurable_pw1 s) measurableSet_Iio]
    have : (fun y : ℝ => (max y 0) ^ (1 / s)) ⁻¹' Set.Iio 0 = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact Real.rpow_nonneg (le_max_right _ _) _
    rw [this, measure_empty]
  · have hder : HasDerivAt (fun u : ℝ => 1 - Real.exp (-u)) 1 0 := by
      have h := ((hasDerivAt_neg (0:ℝ)).exp).const_sub 1
      simpa using h
    have hslope : Tendsto (fun u : ℝ => (1 - Real.exp (-u)) / u) (𝓝[>] 0) (𝓝 1) := by
      have h := hder.tendsto_slope_zero_right
      simp only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul] at h
      exact h.congr fun u => by rw [inv_mul_eq_div]
    have hpow : Tendsto (fun t : ℝ => t ^ s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
        rw [Real.zero_rpow hs.ne'] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.rpow_pos_of_pos ht _
    refine (hslope.comp hpow).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0:ℝ) < t := ht
    have h : (rhoS s).real (Set.Iic t) = (expMeasure 1).real (Set.Iic (t ^ s)) := by
      unfold rhoS
      rw [measureReal_def, Measure.map_apply (measurable_pw1 s) measurableSet_Iic]
      congr 2
      ext y
      have := pw_le_iff (y := y) hs one_pos ht0.le
      rwa [one_mul, div_one] at this
    simp only [Function.comp]
    rw [h, expMeasure_real_Iic (Real.rpow_nonneg ht0.le _)]

lemma mp_wt (s : ℝ) (d : ℕ) :
    MeasurePreserving (fun (Y : Sym2 (Cube d) → ℝ) (e : Sym2 (Cube d)) => wt s d Y e) (marks d)
      (Measure.pi fun _ => rsc s (rhoS s) d) := by
  unfold marks
  exact measurePreserving_pi (fun _ : Sym2 (Cube d) => expMeasure 1)
    (fun _ => rsc s (rhoS s) d) (f := fun _ y => ((d:ℝ) * max y 0) ^ (1 / s))
    fun _ => ⟨measurable_pw s _, (rsc_eq s d).symm⟩

lemma wt_nonneg' (s : ℝ) (d : ℕ) (Y : Sym2 (Cube d) → ℝ) (e : Sym2 (Cube d)) : 0 ≤ wt s d Y e :=
  Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) _

/-! ## Measurability -/

section meas

variable {d : ℕ} {lam : ℝ} {Δ : ℕ}

lemma measurableSet_card_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (B : ι → Set Ω)
    (hB : ∀ i, MeasurableSet (B i)) (S : Ω → Finset ι) (hS : ∀ ω i, i ∈ S ω ↔ ω ∈ B i) (n : ℕ) :
    MeasurableSet {ω | #(S ω) ≤ n} := by
  classical
  have h : (fun ω => (#(S ω) : ℝ)) = fun ω => ∑ i, (B i).indicator (fun _ => (1:ℝ)) ω := by
    funext ω
    simp only [Set.indicator_apply]
    rw [sum_boole]
    congr 2
    ext i; simp [hS]
  have hm : Measurable fun ω => (#(S ω) : ℝ) := by
    rw [h]
    exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (hB i)
  have e : {ω | #(S ω) ≤ n} = {ω | (#(S ω) : ℝ) ≤ n} := by ext ω; simp
  rw [e]
  exact measurableSet_le hm measurable_const

lemma measurableSet_R1 (e : Sym2 (Cube d)) :
    MeasurableSet {W : Sym2 (Cube d) → ℝ | R1 (Q d) isEvenV lam Δ W e} := by
  have h : {W : Sym2 (Cube d) → ℝ | R1 (Q d) isEvenV lam Δ W e}
      = {W | W e ≤ lam} ∩ ⋂ x ∈ (univ.filter fun x => x ∈ e ∧ isEvenV x),
          {W | #(openNb (Q d) lam W x) ≤ Δ} := by
    ext W
    simp only [Rule.R1, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, mem_filter, mem_univ,
      true_and, and_imp]
  rw [h]
  refine (measurableSet_le (measurable_pi_apply _) measurable_const).inter
    (Finset.measurableSet_biInter _ fun x _ => ?_)
  exact measurableSet_card_le (fun u => {W | u ∈ openNb (Q d) lam W x})
    (fun u => measurableSet_openNb x u) _ (fun _ _ => Iff.rfl) Δ

lemma measurableSet_Ret (e : Sym2 (Cube d)) :
    MeasurableSet {W : Sym2 (Cube d) → ℝ | Ret (Q d) isEvenV lam Δ W e} := by
  classical
  have h : {W : Sym2 (Cube d) → ℝ | Ret (Q d) isEvenV lam Δ W e}
      = {W | R1 (Q d) isEvenV lam Δ W e} ∩ ⋂ x ∈ (univ.filter fun x => x ∈ e ∧ ¬ isEvenV x),
          {W | #((openNb (Q d) lam W x).filter fun y => R1 (Q d) isEvenV lam Δ W s(x, y)) ≤ Δ} := by
    ext W
    simp only [Rule.Ret, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, mem_filter, mem_univ,
      true_and, and_imp]
  rw [h]
  refine (measurableSet_R1 e).inter (Finset.measurableSet_biInter _ fun x _ => ?_)
  refine measurableSet_card_le (fun u => {W | u ∈ openNb (Q d) lam W x}
    ∩ {W | R1 (Q d) isEvenV lam Δ W s(x, u)})
    (fun u => (measurableSet_openNb x u).inter (measurableSet_R1 _)) _ (fun W u => ?_) Δ
  rw [mem_filter]; rfl

lemma measurable_trunc :
    Measurable fun W : Sym2 (Cube d) → ℝ => trunc (Q d) isEvenV lam Δ W := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  unfold trunc
  exact Measurable.ite ((measurableSet_le (measurable_pi_apply _) measurable_const).inter
    (measurableSet_Ret e).compl) measurable_const (measurable_pi_apply _)

lemma measurableSet_M0 (L : ℝ) (k : ℕ) (e : Sym2 (Cube d)) :
    MeasurableSet {W : Sym2 (Cube d) → ℝ | e ∈ M0 (Q d) isEvenV L Δ k W} := by
  induction e using Sym2.ind with
  | _ a b =>
    have h : {W : Sym2 (Cube d) → ℝ | s(a, b) ∈ M0 (Q d) isEvenV L Δ k W}
        = {_W | s(a, b) ∈ (Q d).edgeFinset} ∩
          {W | trunc (Q d) isEvenV (2*L) Δ W s(a, b)
            < msg (Q d) L 2 (trunc (Q d) isEvenV (2*L) Δ W) (k+1) false a b
              + msg (Q d) L 2 (trunc (Q d) isEvenV (2*L) Δ W) (k+1) false b a} := by
      ext W
      simp only [M0, fac, mem_filter, symF_mk, Set.mem_setOf_eq, Set.mem_inter_iff]
    have hmm : ∀ x y : Cube d, Measurable fun W : Sym2 (Cube d) → ℝ =>
        msg (Q d) L 2 (trunc (Q d) isEvenV (2*L) Δ W) (k+1) false x y := fun x y =>
      (measurable_msg (G := Q d) (L := L) (r := 2) one_le_two (k+1) false x y).comp
        measurable_trunc
    rw [h]
    exact (MeasurableSet.const _).inter (measurableSet_lt
      ((measurable_pi_apply _).comp measurable_trunc) ((hmm a b).add (hmm b a)))

end meas

/-! ## The rule looks only at the edges of the cube -/

lemma M0_dep {d : ℕ} {L : ℝ} (hL : 0 ≤ L) {Δ k : ℕ} {W1 W2 : Sym2 (Cube d) → ℝ}
    (h1 : ∀ e, 0 ≤ W1 e) (h2 : ∀ e, 0 ≤ W2 e) (h : ∀ e ∈ (Q d).edgeSet, W1 e = W2 e) :
    M0 (Q d) isEvenV L Δ k W1 = M0 (Q d) isEvenV L Δ k W2 := by
  classical
  set lam := 2 * L with hlam
  have hnb : ∀ x, openNb (Q d) lam W1 x = openNb (Q d) lam W2 x := fun x =>
    filter_congr fun y hy => by
      rw [h s(x, y) ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)]
  have hR1 : ∀ e ∈ (Q d).edgeSet,
      (R1 (Q d) isEvenV lam Δ W1 e ↔ R1 (Q d) isEvenV lam Δ W2 e) := by
    intro e he
    unfold Rule.R1
    rw [h e he]
    simp only [hnb]
  have htr : ∀ e ∈ (Q d).edgeSet,
      trunc (Q d) isEvenV lam Δ W1 e = trunc (Q d) isEvenV lam Δ W2 e := by
    intro e he
    have hRet : Ret (Q d) isEvenV lam Δ W1 e ↔ Ret (Q d) isEvenV lam Δ W2 e := by
      have hf : ∀ x, ((openNb (Q d) lam W1 x).filter fun y => R1 (Q d) isEvenV lam Δ W1 s(x, y))
          = (openNb (Q d) lam W2 x).filter fun y => R1 (Q d) isEvenV lam Δ W2 s(x, y) := by
        intro x
        rw [hnb]
        refine filter_congr fun y hy => hR1 _ ?_
        exact (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_filter.1 hy).1
      unfold Rule.Ret
      simp only [hR1 e he, hf]
    unfold trunc
    simp only [h e he, hRet]
  have hmsg : ∀ b v u, msg (Q d) L 2 (trunc (Q d) isEvenV lam Δ W1) (k+1) b v u
      = msg (Q d) L 2 (trunc (Q d) isEvenV lam Δ W2) (k+1) b v u := by
    intro b v u
    refine msg_congr (N := fun x => (Q d).neighborFinset x) hL (trunc_nonneg (by linarith) h1)
      (trunc_nonneg (by linarith) h2) (fun x y hxy _ =>
        (SimpleGraph.mem_neighborFinset _ _ _).2 hxy) (k+1) b v u fun x _ y hy => Or.inl ?_
    exact htr _ ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)
  unfold M0 fac
  refine filter_congr fun e he => ?_
  have heQ := SimpleGraph.mem_edgeFinset.1 he
  induction e using Sym2.ind with
  | _ a b => rw [symF_mk, symF_mk, ← hlam, htr _ heQ, hmsg, hmsg]

/-! ## Where the truncation changes the rule -/

lemma changed {d : ℕ} {L : ℝ} (hL : 0 ≤ L) {Δ k : ℕ} (hΔ : k + 2 ≤ Δ) {W : Sym2 (Cube d) → ℝ}
    (hW : ∀ e, 0 ≤ W e) {v u : Cube d} (hvu : (Q d).Adj v u)
    (h : ¬ (s(v, u) ∈ M0 (Q d) isEvenV L Δ k W
      ↔ s(v, u) ∈ fac (Q d) W (msg (Q d) L 2 W (k+1) false))) :
    W s(v, u) ≤ 2 * L ∧ (Far (Q d) (2*L) W (Δ+1-(k+2)) (k+2) ∅ v
      ∨ Far (Q d) (2*L) W (Δ+1-(k+2)) (k+2) ∅ u) := by
  classical
  set lam := 2 * L with hlam
  have hl : 0 ≤ lam := by linarith
  set T := trunc (Q d) isEvenV lam Δ W with hT
  have hT0 : ∀ e, 0 ≤ T e := trunc_nonneg hl hW
  have hopen : W s(v, u) ≤ lam := by
    by_contra hc
    have hTe : T s(v, u) = W s(v, u) := by
      rw [hT]; unfold trunc; rw [if_neg fun c => hc c.1]
    refine h (iff_of_false (fun c => ?_) fun c => ?_)
    · exact hc (M0_mem hL hW c).2
    · have c2 := (mem_filter.1 c).2
      rw [symF_mk] at c2
      have m1 := (msg_mem (G := Q d) (r := 2) one_le_two hL hW (k+1) false v u).2
      have m2 := (msg_mem (G := Q d) (r := 2) one_le_two hL hW (k+1) false u v).2
      exact hc (by linarith)
  refine ⟨hopen, ?_⟩
  set N := fun x => openNb (Q d) lam W x with hN
  have hfar : ∀ a x : Cube d, x ∈ ball N (k+1) a → ¬ Same (Q d) lam T W x →
      Far (Q d) lam W (Δ+1-(k+2)) (k+2) ∅ a := by
    intro a x hx hs
    unfold Same at hs
    push Not at hs
    obtain ⟨y, hy, hne, hcl⟩ := hs
    have hxy : (Q d).Adj x y := (SimpleGraph.mem_neighborFinset _ _ _).1 hy
    have hbig : W s(x, y) ≤ lam ∧ ¬ Ret (Q d) isEvenV lam Δ W s(x, y) := by
      by_contra hc
      exact hne (by rw [hT]; unfold trunc; rw [if_neg hc])
    have hz : ∃ z ∈ s(x, y), Δ < #(openNb (Q d) lam W z) := by
      obtain ⟨hw, hr⟩ := hbig
      unfold Rule.Ret at hr
      rw [not_and] at hr
      by_cases h1 : R1 (Q d) isEvenV lam Δ W s(x, y)
      · have h2 := hr h1
        push Not at h2
        obtain ⟨z, hz, -, hz'⟩ := h2
        exact ⟨z, hz, lt_of_lt_of_le hz' (card_filter_le _ _)⟩
      · unfold Rule.R1 at h1
        rw [not_and] at h1
        have h2 := h1 hw
        push Not at h2
        obtain ⟨z, hz, -, hz'⟩ := h2
        exact ⟨z, hz, hz'⟩
    obtain ⟨z, hz, hzb⟩ := hz
    have hyN : y ∈ N x := mem_filter.2 ⟨hy, hbig.1⟩
    have hzball : z ∈ ball N (k+2) a := by
      rcases Sym2.mem_iff.1 hz with c | c
      · rw [c]; exact ball_mono _ _ hx
      · rw [c]; exact ball_step _ _ _ _ hx hyN
    refine far_of_ball (k+2) ∅ a z (notMem_empty _) ?_ (by rw [card_empty]; omega)
    simpa only [sdiff_empty] using hzball
  by_contra hc
  rw [not_or] at hc
  have hsame : ∀ a : Cube d, ¬ Far (Q d) lam W (Δ+1-(k+2)) (k+2) ∅ a →
      ∀ x ∈ ball N (k+1) a, Same (Q d) (2*L) T W x := by
    intro a ha x hx
    by_contra hs
    exact ha (hfar a x hx hs)
  refine h ?_
  exact fac_congr (N := N) hL hT0 hW (fun x y hxy ho => by
    refine mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hxy, ?_⟩
    rcases ho with ho | ho
    · rw [← trunc_eq_of_le ho]; exact ho
    · exact ho) (k+1) hvu (hsame v hc.1) (hsame u hc.2)

/-! ## The limit of the probability of one edge -/

/-- `d E[1_{e ∈ fac} φ(W_e)]` on the cube, to within `ε`, for `k` then `d` large. -/
lemma edge_value {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφc : Continuous φ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, 0 ≤ x → x ≤ 2 * L → |φ x| ≤ B)
    (hPhi : Continuous (Phi s φ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ᶠ d : ℕ in atTop, ∀ v u : Cube d, (Q d).Adj v u →
      |(d:ℝ) * ∫ W, (fac (Q d) W (msg (Q d) L 2 W (k+1) false) : Set (Sym2 (Cube d))).indicator
          (fun e => φ (W e)) s(v, u) ∂(Measure.pi fun _ => rsc s (rhoS s) d)
        - ∫ x, Phi s φ (Ulim 2 s L x.1 + Ulim 2 s L x.2) ∂(gam 2).prod (gam 2)| < ε := by
  have hr1 : (1:ℕ) ≤ 2 := one_le_two
  have hρ := isCostLaw_rhoS hs
  have := isProb_gam hr1
  have hgood := fun b k => good_ext (r := 2) hr1 hs hL k b
  have hUU : ∀ᵐ t ∂gam 2, Tendsto (fun k => ext 2 s L k false t) atTop (𝓝 (Ulim 2 s L t)) :=
    ae_of_all _ (tendsto_U hr1 hs hL)
  have l1 := tendsto_bounded_double hr1 hPhi (hgood false) hUU
  have m1 := (tendsto_add_atTop_iff_nat 1).2 l1
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (m1.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  refine ⟨k₀, fun k hk => ?_⟩
  have hk1 := hk₀ k hk
  rw [Real.dist_eq] at hk1
  -- clip `φ` outside `[0, 2L]`
  set ψ : ℝ → ℝ := fun x => max (-B) (min B (φ x)) with hψ
  have hψm : Measurable ψ := measurable_const.max (measurable_const.min hφm)
  have hψB : ∀ x, |ψ x| ≤ B := fun x => abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hψφ : ∀ x, 0 ≤ x → x ≤ 2 * L → ψ x = φ x := by
    intro x h1 h2
    have := abs_le.1 (hB x h1 h2)
    simp only [hψ, min_eq_right this.2, max_eq_right this.1]
  have htree := tendsto_tree hr1 hs hL hρ hφm hφc.continuousOn hB (k+1) false
    (S := fun c => Set.Iio (min (2*L) c)) (Or.inl fun _ => rfl)
  have htree' := (tendsto_add_atTop_iff_nat (f := fun d : ℕ => _) 0).2 htree
  set Lam : ℝ := (2 * L) ^ s with hLam
  have hLam0 : 0 ≤ Lam := Real.rpow_nonneg (by linarith) _
  have herr : Tendsto (fun d : ℕ => 2 * B * Lam ^ 2 * Ccoll Lam (k+1) / d) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hshift : Tendsto (fun d : ℕ => (d:ℝ) * ∫ x, (Set.Iio (min (2*L) (x.2.1 + x.2.2))).indicator
        φ x.1 ∂(rsc s (rhoS s) d).prod ((tl (rsc s (rhoS s) d) (d-1) L 2 (k+1) false).prod
          (tl (rsc s (rhoS s) d) (d-1) L 2 (k+1) false))) atTop
      (𝓝 (∫ x, Phi s φ (ext 2 s L (k+1) false x.1 + ext 2 s L (k+1) false x.2)
        ∂(gam 2).prod (gam 2))) := by
    refine (tendsto_add_atTop_iff_nat 1).1 (htree.congr fun n => ?_)
    rw [Nat.add_sub_cancel]
  filter_upwards [(herr.add (hshift.sub_const _).abs).eventually (gt_mem_nhds
    (show (0:ℝ) + |(∫ x, Phi s φ (ext 2 s L (k+1) false x.1 + ext 2 s L (k+1) false x.2)
        ∂(gam 2).prod (gam 2)) - (∫ x, Phi s φ (ext 2 s L (k+1) false x.1
        + ext 2 s L (k+1) false x.2) ∂(gam 2).prod (gam 2))| < ε / 2 by
      rw [sub_self, abs_zero, add_zero]; exact half_pos hε)), eventually_ge_atTop 1]
    with d hd hd1 v u hvu
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hd
  set μ := rsc s (rhoS s) (n+1) with hμ
  set F : ℝ × ℝ × ℝ → ℝ := fun x => (Set.Iio (min (2*L) (x.2.1 + x.2.2))).indicator ψ x.1 with hF
  have hFm : Measurable F := by
    have e : F = fun x => if x.1 < min (2*L) (x.2.1 + x.2.2) then ψ x.1 else 0 := by
      funext x
      simp only [hF, Set.indicator_apply, Set.mem_Iio]
    rw [e]
    exact Measurable.ite (measurableSet_lt measurable_fst (measurable_const.min
      ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))))
      (hψm.comp measurable_fst) measurable_const
  have hFB : ∀ x, |F x| ≤ B := by
    intro x
    simp only [hF, Set.indicator_apply]
    split_ifs
    exacts [hψB _, by simpa using hB0]
  have hF0 : ∀ x : ℝ × ℝ × ℝ, 2 * L < x.1 → F x = 0 := by
    intro x hx
    refine Set.indicator_of_notMem (fun h => ?_) _
    exact absurd (lt_of_lt_of_le h (min_le_left _ _)) (not_lt.2 hx.le)
  have hμL : μ.real (Set.Iic (2 * L)) ≤ Lam / ((n+1 : ℕ):ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.2 (Nat.succ_pos n)), mul_comm]
    exact rsc_Iic hs (by linarith) (Nat.succ_pos n)
  have htr := transfer (G := Q (n+1)) (r := 2) (L := L) hr1 hL (μ := μ) (n := n)
    (regular_cube (n+1)) hLam0 hμL hFm hFB hF0 (k+1) false false hvu
  -- the two integrals
  have hnn : ∀ᵐ W ∂(Measure.pi fun _ : Sym2 (Cube (n+1)) => μ), ∀ e, 0 ≤ W e := by
    refine ae_all_iff.2 fun e => ?_
    exact (measurePreserving_eval (fun _ : Sym2 (Cube (n+1)) => μ) e).quasiMeasurePreserving.ae
      (rsc_nonneg s (n+1))
  have e1 : ∫ W, (fac (Q (n+1)) W (msg (Q (n+1)) L 2 W (k+1) false)
          : Set (Sym2 (Cube (n+1)))).indicator (fun e => φ (W e)) s(v, u)
          ∂(Measure.pi fun _ => μ)
      = ∫ W, F (W s(v, u), msg (Q (n+1)) L 2 W (k+1) false v u,
          msg (Q (n+1)) L 2 W (k+1) false u v) ∂(Measure.pi fun _ => μ) := by
    refine integral_congr_ae (hnn.mono fun W hW => ?_)
    have m1 := (msg_mem (G := Q (n+1)) (r := 2) one_le_two hL hW (k+1) false v u).2
    have m2 := (msg_mem (G := Q (n+1)) (r := 2) one_le_two hL hW (k+1) false u v).2
    have hmem : s(v, u) ∈ fac (Q (n+1)) W (msg (Q (n+1)) L 2 W (k+1) false)
        ↔ W s(v, u) < min (2*L) (msg (Q (n+1)) L 2 W (k+1) false v u
            + msg (Q (n+1)) L 2 W (k+1) false u v) := by
      unfold fac
      rw [mem_filter, symF_mk, min_eq_right (by linarith)]
      exact and_iff_right (SimpleGraph.mem_edgeFinset.2 hvu)
    simp only [hF, Set.indicator_apply, Set.mem_Iio, mem_coe, hmem]
    split_ifs with h
    · exact (hψφ _ (hW _) (h.le.trans (min_le_left _ _))).symm
    · rfl
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have e2 : ∫ x, F x ∂μ.prod ((tl μ n L 2 (k+1) false).prod (tl μ n L 2 (k+1) false))
      = ∫ x, (Set.Iio (min (2*L) (x.2.1 + x.2.2))).indicator φ x.1
          ∂μ.prod ((tl μ n L 2 (k+1) false).prod (tl μ n L 2 (k+1) false)) := by
    refine integral_congr_ae ?_
    have h0 : ∀ᵐ x ∂μ.prod ((tl μ n L 2 (k+1) false).prod (tl μ n L 2 (k+1) false)), 0 ≤ x.1 :=
      Measure.quasiMeasurePreserving_fst.ae (rsc_nonneg s (n+1))
    refine h0.mono fun x hx => ?_
    simp only [hF, Set.indicator_apply, Set.mem_Iio]
    split_ifs with h
    · exact hψφ _ hx (h.le.trans (min_le_left _ _))
    · rfl
  rw [e1]
  rw [e2] at htr
  set I1 := ∫ W, F (W s(v, u), msg (Q (n+1)) L 2 W (k+1) false v u,
    msg (Q (n+1)) L 2 W (k+1) false u v) ∂(Measure.pi fun _ => μ)
  set I2 := ∫ x, (Set.Iio (min (2*L) (x.2.1 + x.2.2))).indicator φ x.1
    ∂μ.prod ((tl μ n L 2 (k+1) false).prod (tl μ n L 2 (k+1) false))
  set I3 := ∫ x, Phi s φ (ext 2 s L (k+1) false x.1 + ext 2 s L (k+1) false x.2)
    ∂(gam 2).prod (gam 2)
  set I4 := ∫ x, Phi s φ (Ulim 2 s L x.1 + Ulim 2 s L x.2) ∂(gam 2).prod (gam 2)
  set D : ℝ := ((n+1 : ℕ):ℝ) with hD
  have hD0 : 0 < D := Nat.cast_pos.2 (Nat.succ_pos n)
  have h1 : |D * I1 - D * I2| ≤ 2 * B * Lam ^ 2 * Ccoll Lam (k+1) / D := by
    rw [← mul_sub, abs_mul, abs_of_pos hD0]
    refine (mul_le_mul_of_nonneg_left htr hD0.le).trans_eq ?_
    field_simp
  have h2 := abs_sub_le (D * I1) (D * I2) I4
  have h3 := abs_sub_le (D * I2) I3 I4
  linarith

/-! ## Lemma 6.1 -/

set_option maxHeartbeats 1600000 in
theorem localRule : LocalRule := by
  classical
  intro s lam η hs hlam hη
  set L : ℝ := lam / 2 with hL
  have hL0 : 0 ≤ L := by positivity
  have h2L : 2 * L = lam := by rw [hL]; ring
  set Lam : ℝ := lam ^ s with hLam
  have hLam0 : 0 ≤ Lam := Real.rpow_nonneg hlam.le _
  have hr1 : (1:ℕ) ≤ 2 := one_le_two
  have hcg : Continuous (Phi s (gainφ L)) := by
    rw [funext (Phi_gain hs L)]
    exact ((continuous_ppow hs).const_mul _).sub ((continuous_ppow (by linarith)).const_mul _)
  have hc1 : Continuous (Phi s fun _ => 1) := by
    rw [funext (Phi_one hs)]; exact continuous_ppow hs
  have hgc : Continuous (gainφ L) := by unfold gainφ; fun_prop
  have hgB : ∀ x, 0 ≤ x → x ≤ 2 * L → |gainφ L x| ≤ lam := by
    intro x h1 h2
    unfold gainφ
    rw [max_eq_left h1, abs_le]
    constructor <;> linarith
  obtain ⟨k1, hk1⟩ := edge_value hs hL0 (φ := fun _ => 1) measurable_const continuous_const
    zero_le_one (by simp) hc1 (half_pos hη)
  obtain ⟨k2, hk2⟩ := edge_value hs hL0 (φ := gainφ L) hgc.measurable hgc hlam.le hgB hcg
    (show 0 < η / 2 by linarith)
  set k := max k1 k2 with hk
  have hα : alphaL s lam = ∫ x, Phi s (fun _ => 1) (Ulim 2 s L x.1 + Ulim 2 s L x.2)
      ∂(gam 2).prod (gam 2) := by
    unfold alphaL
    simp only [Phi_one hs, ← hL]
  have hgl : ∫ x, Phi s (gainφ L) (Ulim 2 s L x.1 + Ulim 2 s L x.2) ∂(gam 2).prod (gam 2)
      = 2 * gLim 2 s L := by
    unfold gLim; ring
  -- the choice of `Δ`
  set err : ℕ → ℝ := fun Δ => 2 * Lam * (Lam ^ (Δ+1-(k+2)-1) / (Δ+1-(k+2)-1).factorial
    * (2 + Lam) ^ (k+2)) with herr
  have herrlim : Tendsto err atTop (𝓝 0) := by
    have h := ((FloorSemiring.tendsto_pow_div_factorial_atTop Lam).comp
      (tendsto_sub_atTop_nat (k+2))).mul_const ((2 + Lam) ^ (k+2))
    rw [zero_mul] at h
    have h' := h.const_mul (2 * Lam)
    rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop (k+2)] with Δ hΔ
    have e : Δ + 1 - (k+2) - 1 = Δ - (k+2) := by omega
    simp only [herr, e, Function.comp]
  set η1 : ℝ := min (η / 2) (η / (4 * (lam + 1))) with hη1
  have hη10 : 0 < η1 := lt_min (half_pos hη) (div_pos hη (by linarith))
  obtain ⟨Δ, hΔ1, hΔk⟩ := ((herrlim.eventually (gt_mem_nhds hη10)).and
    (eventually_ge_atTop (k+2))).exists
  set D0 : ℕ := 4 * ((1 + 2 * Δ + 2 * Δ * (2 * Δ)) * (2 * Δ + 1) ^ (k+1)) with hD0
  set c : ℝ := η ^ 2 / (lam * (D0 + 2)) ^ 2 with hc
  have hcpos : 0 < lam * ((D0:ℝ) + 2) := mul_pos hlam (by positivity)
  have hc0 : 0 < c := div_pos (pow_pos hη 2) (pow_pos hcpos 2)
  refine ⟨D0, c, hc0, ?_⟩
  filter_upwards [hk1 k (le_max_left _ _), hk2 k (le_max_right _ _), eventually_ge_atTop 1]
    with d he1 he2 hd1
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
  set M : (Sym2 (Cube d) → ℝ) → Finset (Sym2 (Cube d)) :=
    fun Y => M0 (Q d) isEvenV L Δ (k+1-1) (wt s d Y) with hM
  have hkk : k + 1 - 1 = k := by omega
  simp only [hkk] at hM
  set M' : (Sym2 (Cube d) → ℝ) → Finset (Sym2 (Cube d)) :=
    fun Y => M0 (Q d) isEvenV L Δ k (wt s d Y) with hM'
  set μ := rsc s (rhoS s) d with hμ
  have hμp : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set P : Measure (Sym2 (Cube d) → ℝ) := Measure.pi fun _ => μ with hP
  have hPp : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have hmp : MeasurePreserving (fun (Y : Sym2 (Cube d) → ℝ) e => wt s d Y e) (marks d) P :=
    mp_wt s d
  have hwm : Measurable fun (Y : Sym2 (Cube d) → ℝ) e => wt s d Y e := hmp.measurable
  have hMm : ∀ e, MeasurableSet {Y | e ∈ M' Y} := fun e =>
    (measurableSet_M0 L k e).preimage hwm
  have hW0 : ∀ Y e, 0 ≤ wt s d Y e := wt_nonneg' s d
  have hMprop : ∀ Y, ∀ e ∈ M' Y, e ∈ (Q d).edgeSet ∧ wt s d Y e ≤ lam := by
    intro Y e he
    have h := M0_mem hL0 (hW0 Y) he
    exact ⟨h.1, h2L ▸ h.2⟩
  -- the edges changed by the truncation
  set F : Sym2 (Cube d) → Set (Sym2 (Cube d) → ℝ) := fun e =>
    {W | e ∈ fac (Q d) W (msg (Q d) L 2 W (k+1) false)} with hF
  have hFm : ∀ e, MeasurableSet (F e) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      have h : F s(a, b) = {_W | s(a, b) ∈ (Q d).edgeFinset} ∩
          {W | W s(a, b) < msg (Q d) L 2 W (k+1) false a b
            + msg (Q d) L 2 W (k+1) false b a} := by
        ext W
        simp only [hF, fac, mem_filter, symF_mk, Set.mem_setOf_eq, Set.mem_inter_iff]
      rw [h]
      exact (MeasurableSet.const _).inter (measurableSet_lt (measurable_pi_apply _)
        ((measurable_msg (G := Q d) one_le_two _ _ _ _).add (measurable_msg (G := Q d) one_le_two _ _ _ _)))
  have hnn : ∀ᵐ W ∂P, ∀ e, 0 ≤ W e := by
    refine ae_all_iff.2 fun e => ?_
    exact (measurePreserving_eval (fun _ : Sym2 (Cube d) => μ) e).quasiMeasurePreserving.ae
      (rsc_nonneg s d)
  set G : Sym2 (Cube d) → Set (Sym2 (Cube d) → ℝ) := fun e =>
    {W | e ∈ M0 (Q d) isEvenV L Δ k W} with hG
  have hGm : ∀ e, MeasurableSet (G e) := fun e => measurableSet_M0 L k e
  have hdiff : ∀ v u : Cube d, (Q d).Adj v u →
      (d:ℝ) * P.real (symmDiff (G s(v, u)) (F s(v, u))) ≤ err Δ := by
    intro v u hvu
    set m := Δ + 1 - (k+2) with hm
    set S : Cube d → Set (Sym2 (Cube d) → ℝ) := fun a =>
      {W | W s(v, u) ≤ lam ∧ Far (Q d) lam W m (k+2) ∅ a} with hS
    have hsub : symmDiff (G s(v, u)) (F s(v, u)) ≤ᵐ[P] (S v ∪ S u : Set _) := by
      refine hnn.mono fun W hW h => ?_
      have h' : ¬ (s(v, u) ∈ M0 (Q d) isEvenV L Δ k W
          ↔ s(v, u) ∈ fac (Q d) W (msg (Q d) L 2 W (k+1) false)) := by
        rcases h with ⟨a, b⟩ | ⟨a, b⟩
        · exact fun c => b (c.1 a)
        · exact fun c => b (c.2 a)
      have := changed hL0 hΔk hW hvu h'
      rw [h2L] at this
      rcases this.2 with c | c
      · exact Or.inl ⟨this.1, c⟩
      · exact Or.inr ⟨this.1, c⟩
    have h1 : P.real (symmDiff (G s(v, u)) (F s(v, u))) ≤ P.real (S v) + P.real (S u) :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
        (measureReal_union_le _ _)
    have hdeg : ∀ x : Cube d, #((Q d).neighborFinset x) ≤ d := fun x =>
      le_of_eq (regular_cube d x)
    have hμI : (d:ℝ) * μ.real (Set.Iic lam) ≤ Lam := rsc_Iic hs hlam.le hd1
    have h2 : ∀ a, P.real (S a) ≤ μ.real (Set.Iic lam)
        * (Lam ^ (m-1) / (m-1).factorial * (2 + Lam) ^ (k+2)) := fun a =>
      prob_open_far μ hdeg hμI s(v, u) (show 1 ≤ m by omega) (k+2) a
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add (h2 v) (h2 u))) hd0.le
    refine h3.trans ?_
    set Z := Lam ^ (m-1) / (m-1).factorial * (2 + Lam) ^ (k+2) with hZ
    have hZ0 : 0 ≤ Z := mul_nonneg (div_nonneg (pow_nonneg hLam0 _) (Nat.cast_nonneg _))
      (pow_nonneg (by linarith) _)
    have h4 := mul_le_mul_of_nonneg_right hμI (show 0 ≤ 2 * Z by linarith)
    have e : err Δ = 2 * Lam * Z := by simp only [herr, hZ, hm]
    rw [e]
    linear_combination h4
  have hedge : ∀ v u : Cube d, (Q d).Adj v u →
      |(d:ℝ) * P.real (G s(v, u)) - alphaL s lam| < η := by
    intro v u hvu
    have h1 := he1 v u hvu
    have e : ∫ W, (fac (Q d) W (msg (Q d) L 2 W (k+1) false) : Set (Sym2 (Cube d))).indicator
        (fun _ => (1:ℝ)) s(v, u) ∂P = P.real (F s(v, u)) := by
      have e' : (fun W : Sym2 (Cube d) → ℝ => (fac (Q d) W (msg (Q d) L 2 W (k+1) false)
            : Set (Sym2 (Cube d))).indicator (fun _ => (1:ℝ)) s(v, u))
          = (F s(v, u)).indicator fun _ => 1 := by
        funext W
        simp only [Set.indicator_apply, hF, mem_coe, Set.mem_setOf_eq]
      rw [e', integral_indicator_const _ (hFm _), smul_eq_mul, mul_one]
    rw [e, ← hα] at h1
    have h2 := abs_measureReal_sub_le_measureReal_symmDiff (μ := P) (hGm s(v, u)).nullMeasurableSet
      (hFm s(v, u)).nullMeasurableSet
    have h3 := (mul_le_mul_of_nonneg_left h2 hd0.le).trans (hdiff v u hvu)
    have h4 : |(d:ℝ) * P.real (G s(v, u)) - d * P.real (F s(v, u))| ≤ err Δ := by
      rw [← mul_sub, abs_mul, abs_of_pos hd0]; exact h3
    have h5 := abs_sub_le ((d:ℝ) * P.real (G s(v, u))) (d * P.real (F s(v, u))) (alphaL s lam)
    have h6 : err Δ < η / 2 := lt_of_lt_of_le hΔ1 (min_le_left _ _)
    linarith
  -- the expectation of the gain
  have hgain : ∀ v u : Cube d, (Q d).Adj v u → 2 * gLim 2 s L - 3 * η / 4
      ≤ (d:ℝ) * ∫ W, (G s(v, u)).indicator (fun W => lam - W s(v, u)) W ∂P := by
    intro v u hvu
    set e := s(v, u) with he
    have h1 := he2 v u hvu
    rw [hgl] at h1
    set g : (Sym2 (Cube d) → ℝ) → ℝ := fun W => max (-lam) (min lam (lam - W e)) with hg
    have hgm : Measurable g := measurable_const.max
      (measurable_const.min (measurable_const.sub (measurable_pi_apply _)))
    have hgB' : ∀ W, |g W| ≤ lam := fun W => abs_le.2
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hgi : Integrable g P := Integrable.of_bound hgm.aestronglyMeasurable lam
      (ae_of_all _ fun W => hgB' W)
    have hgW : ∀ W : Sym2 (Cube d) → ℝ, 0 ≤ W e → W e ≤ lam → g W = lam - W e := by
      intro W h1 h2
      simp only [hg, min_eq_right (show lam - W e ≤ lam by linarith),
        max_eq_right (show -lam ≤ lam - W e by linarith)]
    have hlamF : ∀ W : Sym2 (Cube d) → ℝ, (∀ e, 0 ≤ W e) → W ∈ F e → W e ≤ lam := by
      intro W hW h
      have c := (mem_filter.1 h).2
      rw [he, symF_mk] at c
      have m1 := (msg_mem (G := Q d) (r := 2) one_le_two hL0 hW (k+1) false v u).2
      have m2 := (msg_mem (G := Q d) (r := 2) one_le_two hL0 hW (k+1) false u v).2
      rw [he]; linarith
    have hlamG : ∀ W : Sym2 (Cube d) → ℝ, (∀ e, 0 ≤ W e) → W ∈ G e → W e ≤ lam :=
      fun W hW h => h2L ▸ (M0_mem hL0 hW h).2
    have i1 : ∫ W, (fac (Q d) W (msg (Q d) L 2 W (k+1) false) : Set (Sym2 (Cube d))).indicator
        (fun e' => gainφ L (W e')) e ∂P = ∫ W, (F e).indicator g W ∂P := by
      refine integral_congr_ae (hnn.mono fun W hW => ?_)
      have hmem : e ∈ (fac (Q d) W (msg (Q d) L 2 W (k+1) false) : Set (Sym2 (Cube d)))
          ↔ W ∈ F e := Iff.rfl
      simp only [Set.indicator_apply, hmem]
      split_ifs with h
      · rw [hgW W (hW _) (hlamF W hW h)]
        unfold gainφ
        rw [max_eq_left (hW _), h2L]
      · rfl
    have i2 : ∫ W, (G e).indicator (fun W => lam - W e) W ∂P = ∫ W, (G e).indicator g W ∂P := by
      refine integral_congr_ae (hnn.mono fun W hW => ?_)
      simp only [Set.indicator_apply]
      split_ifs with h
      · exact (hgW W (hW _) (hlamG W hW h)).symm
      · rfl
    rw [i1] at h1
    rw [i2]
    have h2 : ∫ W, (F e).indicator g W ∂P - ∫ W, (G e).indicator g W ∂P
        ≤ lam * P.real (symmDiff (G e) (F e)) := by
      rw [← integral_sub (hgi.indicator (hFm _)) (hgi.indicator (hGm _))]
      have h3 : ∫ W, ((F e).indicator g W - (G e).indicator g W) ∂P
          ≤ ∫ W, (symmDiff (G e) (F e)).indicator (fun _ => lam) W ∂P := by
        refine integral_mono ((hgi.indicator (hFm _)).sub (hgi.indicator (hGm _)))
          ((integrable_const _).indicator ((hGm _).symmDiff (hFm _))) fun W => ?_
        have h4 := abs_le.1 (hgB' W)
        by_cases a : W ∈ F e <;> by_cases b : W ∈ G e <;>
          simp [Set.indicator_apply, Set.mem_symmDiff, a, b] <;> linarith
      refine h3.trans_eq ?_
      rw [integral_indicator_const _ ((hGm _).symmDiff (hFm _)), smul_eq_mul, mul_comm]
    have h5 := mul_le_mul_of_nonneg_left h2 hd0.le
    have h6 : (d:ℝ) * (lam * P.real (symmDiff (G e) (F e))) ≤ η / 4 := by
      have h7 := mul_le_mul_of_nonneg_left ((hdiff v u hvu).trans
        (hΔ1.le.trans (min_le_right _ _))) hlam.le
      have h8 : lam * (η / (4 * (lam + 1))) ≤ η / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      exact le_trans (le_of_eq (by rw [he]; ring)) (h7.trans h8)
    have h9 := (abs_lt.1 h1).1
    rw [mul_sub] at h5
    linarith
  have hcube : ∀ Y Y' : Sym2 (Cube d) → ℝ, (∀ e ∈ (Q d).edgeSet, Y e = Y' e)
      → M' Y = M' Y' := fun Y Y' h => M0_dep hL0 (hW0 Y) (hW0 Y') fun e he => by
    unfold wt; rw [h e he]
  refine ⟨M', hMm, fun Y => ⟨hMprop Y, fun v => M0_deg hL0 (hW0 Y) k v⟩, fun e he => ?_, ?_,
    hcube, ?_⟩
  · -- the probability of one edge
    induction e using Sym2.ind with
    | _ v u =>
      have h : (marks d).real {Y | s(v, u) ∈ M' Y} = P.real (G s(v, u)) := by
        rw [measureReal_def, measureReal_def, ← hmp.measure_preimage (hGm _).nullMeasurableSet]
        rfl
      rw [h]
      exact hedge v u he
  swap
  · -- bounded change at an even vertex
    intro v hv Y Y' hY
    have hW : ∀ e, v ∉ e → wt s d Y e = wt s d Y' e := fun e he => by
      unfold wt; rw [hY e he]
    exact card_symmDiff_le (fun a b hab => by
      obtain ⟨i, hi⟩ := (adj_iff_update a b).1 hab
      have : b = flipAt i a := hi
      rw [this, isEvenV_flipAt, not_not]) hL0 (hW0 Y) (hW0 Y') hv hW Δ k
  -- concentration
  set Γ : (Sym2 (Cube d) → ℝ) → ℝ := fun W =>
    ∑ e, (G e).indicator (fun W => lam - W e) W with hΓ
  have hΓM : ∀ W : Sym2 (Cube d) → ℝ,
      Γ W = ∑ e ∈ M0 (Q d) isEvenV L Δ k W, (lam - W e) := by
    intro W
    simp only [hΓ, Set.indicator_apply, hG, Set.mem_setOf_eq]
    rw [sum_ite_mem, univ_inter]
  have hphi : ∀ Y, phi s lam d Y (M' Y) = lam * 2 ^ d - Γ (fun e => wt s d Y e) := by
    intro Y
    rw [hΓM]
    unfold phi
    simp only [hM']
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have hΓm : Measurable Γ := Finset.measurable_sum _ fun e _ =>
    (measurable_const.sub (measurable_pi_apply _)).indicator (hGm e)
  -- the blocks of marks
  set n := Fintype.card (Ev d) with hn
  have hncard : (n:ℝ) = 2 ^ d / 2 := card_Ev hd1
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by rw [hncard]; positivity
    exact_mod_cast this
  set idx := Fintype.equivFin (Ev d) with hidx
  set ρ1 : Measure (Fin d → ℝ) := Measure.pi fun _ => μ with hρ1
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
  have hrsmp : MeasurePreserving rs P (Measure.pi fun _ => ρ1) := by
    have hinj : Function.Injective fun p : Fin n × Fin d => Ed.ed (idx.symm p.1, p.2) := by
      intro p q h
      have h2 := ed_injective h
      simp only [Prod.mk.injEq] at h2
      exact Prod.ext (idx.symm.injective h2.1) h2.2
    have h1 := mp_inj μ hinj
    have h2 : MeasurePreserving (fun (x : Fin n × Fin d → ℝ) (i : Fin n) (j : Fin d) => x (i, j))
        (Measure.pi fun _ => μ) (Measure.pi fun _ => ρ1) := by
      have hm : Measurable fun (x : Fin n × Fin d → ℝ) (i : Fin n) (j : Fin d) => x (i, j) :=
        measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply _
      refine ⟨hm, ?_⟩
      symm
      refine Measure.pi_eq fun t ht => ?_
      have hu : MeasurePreserving (fun (x : Fin n → Fin d → ℝ) (p : Fin n × Fin d) => x p.1 p.2)
          (Measure.pi fun _ => ρ1) (Measure.pi fun _ => μ) := by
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
  -- `Γ` only looks at the edges of the cube
  set Γ' : (Sym2 (Cube d) → ℝ) → ℝ := fun W => Γ fun e => max (W e) 0 with hΓ'
  have hmaxm : Measurable fun (W : Sym2 (Cube d) → ℝ) e => max (W e) 0 :=
    measurable_pi_iff.2 fun e => (measurable_pi_apply _).max measurable_const
  have hΓ'm : Measurable Γ' := hΓm.comp hmaxm
  have hdep : ∀ W1 W2 : Sym2 (Cube d) → ℝ, (∀ e ∈ (Q d).edgeSet, W1 e = W2 e) →
      Γ' W1 = Γ' W2 := by
    intro W1 W2 h
    have hM12 := M0_dep (d := d) hL0 (Δ := Δ) (k := k) (W1 := fun e => max (W1 e) 0)
      (W2 := fun e => max (W2 e) 0) (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
      (fun e he => by rw [h e he])
    simp only [hΓ', hΓM]
    rw [hM12]
    refine sum_congr rfl fun e he => ?_
    have he' := (M0_mem hL0 (W := fun e => max (W2 e) 0) (fun _ => le_max_right _ _) he).1
    simp only [h e he']
  set f : (Fin n → Fin d → ℝ) → ℝ := fun x => -Γ' (asm x) with hf
  have hfm : Measurable f := (hΓ'm.comp hasmm).neg
  have hfrs : ∀ W, f (rs W) = -Γ' W := by
    intro W
    change -Γ' (asm (rs W)) = -Γ' W
    rw [neg_inj]
    refine hdep _ _ fun e he => ?_
    obtain ⟨a, rfl⟩ := hedgeSet e he
    rw [hasm_ed]
    simp only [hrs, Equiv.symm_apply_apply, Prod.mk.eta]
  have hbd : BoundedDiff f (lam * (D0 + 2)) := by
    intro i x y hxy
    set v0 := (idx.symm i).1 with hv0
    set W1 : Sym2 (Cube d) → ℝ := fun e => max (asm x e) 0 with hW1
    set W2 : Sym2 (Cube d) → ℝ := fun e => max (asm y e) 0 with hW2
    have h01 : ∀ e, 0 ≤ W1 e := fun _ => le_max_right _ _
    have h02 : ∀ e, 0 ≤ W2 e := fun _ => le_max_right _ _
    have hW : ∀ e, v0 ∉ e → W1 e = W2 e := by
      intro e he
      simp only [hW1, hW2]
      by_cases h : ∃ a : Ed d, a.ed = e
      · obtain ⟨a, rfl⟩ := h
        rw [hasm_ed, hasm_ed, hxy (idx a.1)]
        intro hc
        apply he
        have : a.1 = idx.symm i := by rw [← hc, Equiv.symm_apply_apply]
        rw [hv0, ← this]
        exact Sym2.mem_mk_left _ _
      · rw [hasm0 _ _ h, hasm0 _ _ h]
    have hD := card_symmDiff_le (G := Q d) (Ev := isEvenV) (fun a b hab => by
      obtain ⟨j, hj⟩ := (adj_iff_update a b).1 hab
      have : b = flipAt j a := hj
      rw [this, isEvenV_flipAt, not_not]) hL0 h01 h02 (idx.symm i).2 hW Δ k
    set M1 := M0 (Q d) isEvenV L Δ k W1 with hM1
    set M2 := M0 (Q d) isEvenV L Δ k W2 with hM2
    have e1 : Γ' (asm x) = ∑ e ∈ M1, (lam - W1 e) := by simp only [hΓ', hΓM, hM1, hW1]
    have e2 : Γ' (asm y) = ∑ e ∈ M2, (lam - W2 e) := by simp only [hΓ', hΓM, hM2, hW2]
    have hb1 : ∀ e ∈ M1, 0 ≤ lam - W1 e ∧ lam - W1 e ≤ lam := fun e he =>
      ⟨sub_nonneg.2 (h2L ▸ (M0_mem hL0 h01 he).2), sub_le_self _ (h01 e)⟩
    have hb2 : ∀ e ∈ M2, 0 ≤ lam - W2 e ∧ lam - W2 e ≤ lam := fun e he =>
      ⟨sub_nonneg.2 (h2L ▸ (M0_mem hL0 h02 he).2), sub_le_self _ (h02 e)⟩
    set a : Sym2 (Cube d) → ℝ := fun e => if e ∈ M1 then lam - W1 e else 0 with ha
    set b : Sym2 (Cube d) → ℝ := fun e => if e ∈ M2 then lam - W2 e else 0 with hb
    have ea : ∑ e ∈ M1, (lam - W1 e) = ∑ e, a e := by
      simp only [ha]; rw [sum_ite_mem, univ_inter]
    have eb : ∑ e ∈ M2, (lam - W2 e) = ∑ e, b e := by
      simp only [hb]; rw [sum_ite_mem, univ_inter]
    set X := symmDiff M1 M2 ∪ M1.filter (fun e => v0 ∈ e) with hX
    have hpt : ∀ e, |a e - b e| ≤ if e ∈ X then lam else 0 := by
      intro e
      by_cases c1 : e ∈ M1 <;> by_cases c2 : e ∈ M2
      · by_cases c3 : v0 ∈ e
        · have hx : e ∈ X := mem_union_right _ (mem_filter.2 ⟨c1, c3⟩)
          simp only [ha, hb, if_pos c1, if_pos c2, if_pos hx]
          have h1 := hb1 e c1
          have h2 := hb2 e c2
          rw [abs_le]; constructor <;> linarith
        · simp only [ha, hb, if_pos c1, if_pos c2, hW e c3, sub_self, abs_zero]
          split_ifs
          exacts [hlam.le, le_rfl]
      · have hx : e ∈ X := mem_union_left _ (mem_symmDiff.2 (Or.inl ⟨c1, c2⟩))
        simp only [ha, hb, if_pos c1, if_neg c2, if_pos hx, sub_zero]
        have h1 := hb1 e c1
        rw [abs_of_nonneg h1.1]; exact h1.2
      · have hx : e ∈ X := mem_union_left _ (mem_symmDiff.2 (Or.inr ⟨c2, c1⟩))
        simp only [ha, hb, if_neg c1, if_pos c2, if_pos hx, zero_sub, abs_neg]
        have h2 := hb2 e c2
        rw [abs_of_nonneg h2.1]; exact h2.2
      · simp only [ha, hb, if_neg c1, if_neg c2, sub_self, abs_zero]
        split_ifs
        exacts [hlam.le, le_rfl]
    have hXc : #X ≤ D0 + 2 :=
      (card_union_le _ _).trans (Nat.add_le_add hD (M0_deg hL0 h01 k v0))
    have h1 : |f x - f y| = |∑ e, (a e - b e)| := by
      simp only [hf]
      rw [e1, e2, ea, eb, sum_sub_distrib, abs_sub_comm]
      congr 1; ring
    rw [h1]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => hpt e).trans ?_)
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    exact_mod_cast hXc
  -- the mean
  have hmean : (gLim 2 s L - η / 2) * 2 ^ d ≤ ∫ W, Γ W ∂P := by
    have hint : ∀ e, Integrable (fun W => (G e).indicator (fun W => lam - W e) W) P := by
      intro e
      refine Integrable.of_bound ((measurable_const.sub (measurable_pi_apply _)).indicator
        (hGm e)).aestronglyMeasurable lam (hnn.mono fun W hW => ?_)
      simp only [Set.indicator_apply]
      split_ifs with h
      · have h1 : W e ≤ lam := h2L ▸ (M0_mem hL0 hW h).2
        rw [Real.norm_of_nonneg (by linarith)]
        have := hW e; linarith
      · simpa using hlam.le
    have e0 : ∫ W, Γ W ∂P = ∑ a : Ed d, ∫ W, (G a.ed).indicator (fun W => lam - W a.ed) W ∂P := by
      simp only [hΓ]
      rw [integral_finsetSum _ fun e _ => hint e]
      rw [← sum_image (s := univ) (g := Ed.ed) (f := fun e =>
        ∫ W, (G e).indicator (fun W => lam - W e) W ∂P) fun a _ b _ h => ed_injective h]
      symm
      refine sum_subset (subset_univ _) fun e _ he => ?_
      have : e ∉ (Q d).edgeSet := fun h => by
        obtain ⟨a, ha⟩ := hedgeSet e h
        exact he (mem_image.2 ⟨a, mem_univ _, ha⟩)
      refine integral_eq_zero_of_ae (hnn.mono fun W hW => ?_)
      change (G e).indicator (fun W => lam - W e) W = (0:ℝ)
      have hn : W ∉ G e := fun h => this (M0_mem (G := Q d) (Ev := isEvenV) hL0 hW h).1
      exact Set.indicator_of_notMem hn (fun W : Sym2 (Cube d) → ℝ => lam - W e)
    rw [e0]
    have h1 : ∀ a : Ed d, (2 * gLim 2 s L - 3 * η / 4) / d
        ≤ ∫ W, (G a.ed).indicator (fun W => lam - W a.ed) W ∂P := by
      intro a
      rw [div_le_iff₀' hd0]
      exact hgain _ _ (adj_flipAt _ _)
    refine le_trans ?_ (sum_le_sum fun a _ => h1 a)
    rw [sum_const, card_univ, nsmul_eq_mul, card_Ed hd1]
    have h2 : (2:ℝ) ^ d / 2 * d * ((2 * gLim 2 s L - 3 * η / 4) / d)
        = (gLim 2 s L - 3 * η / 8) * 2 ^ d := by
      field_simp; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  clear_value f rs asm Γ' Γ
  have hIf : ∫ x, f x ∂(Measure.pi fun _ => ρ1) = -∫ W, Γ W ∂P := by
    have h := integral_map (μ := P) (φ := rs) hrsmp.measurable.aemeasurable (f := f)
      hfm.aestronglyMeasurable
    rw [hrsmp.map_eq] at h
    rw [h, ← integral_neg]
    refine integral_congr_ae (hnn.mono fun W hW => ?_)
    have e : (fun e => max (W e) 0) = W := funext fun e => max_eq_left (hW e)
    change f (rs W) = -Γ W
    rw [hfrs, hΓ']
    change -Γ (fun e => max (W e) 0) = -Γ W
    rw [e]
  have hmc := mcdiarmid (fun _ : Fin n => ρ1) f hfm (lam * (D0 + 2)) hcpos hn0 hbd
    (η / 2 * 2 ^ d) (by positivity)
  rw [hIf] at hmc
  set Bad : Set (Fin n → Fin d → ℝ) := {x | η / 2 * 2 ^ d ≤ f x - -∫ W, Γ W ∂P} with hBad
  have hBm : MeasurableSet Bad := measurableSet_le measurable_const (hfm.sub_const _)
  have hsub : {Y : Sym2 (Cube d) → ℝ | (bL s lam + η) * 2 ^ d < phi s lam d Y (M' Y)}
      ⊆ (fun Y => rs fun e => wt s d Y e) ⁻¹' Bad := by
    intro Y hY
    change (bL s lam + η) * 2 ^ d < phi s lam d Y (M' Y) at hY
    change η / 2 * 2 ^ d ≤ f (rs fun e => wt s d Y e) - -∫ W, Γ W ∂P
    rw [hfrs]
    have e : Γ' (fun e => wt s d Y e) = Γ fun e => wt s d Y e := by
      rw [hΓ']
      change Γ (fun e => max (wt s d Y e) 0) = Γ fun e => wt s d Y e
      have e' : (fun e => max (wt s d Y e) 0) = fun e => wt s d Y e :=
        funext fun e => max_eq_left (hW0 Y e)
      rw [e']
    rw [e]
    rw [hphi] at hY
    unfold bL at hY
    rw [← hL] at hY
    nlinarith
  have hfin := (measureReal_mono (μ := marks d) hsub (measure_ne_top _ _))
  have hpre : (marks d).real ((fun Y => rs fun e => wt s d Y e) ⁻¹' Bad)
      = (Measure.pi fun _ => ρ1).real Bad := by
    have h := hrsmp.comp hmp
    rw [measureReal_def, measureReal_def, ← h.measure_preimage hBm.nullMeasurableSet]
    rfl
  rw [hpre] at hfin
  refine (hfin.trans hmc).trans (le_of_eq ?_)
  congr 1
  rw [hncard, hc]
  have h2 : (2:ℝ) ^ d ≠ 0 := by positivity
  have h3 := hcpos.ne'
  field_simp

end HyperTours
