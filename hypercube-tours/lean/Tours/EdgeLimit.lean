module

public import Tours.LawLimit

/-!
# Expectations over the edges of a regular graph

Every bounded function of the cost of an edge and of the two messages at its ends, which
vanishes for costs above `2L`, has almost the same expectation in all regular graphs of large
degree, and the limit is computed from the solutions of the recursion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace Tours

variable {r : ℕ} {s L : ℝ}

section transfer

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma measurable_msg (hr1 : 1 ≤ r) (k : ℕ) (b : Bool) (v u : V) :
    Measurable fun W : Sym2 V → ℝ => msg G L r W k b v u := by
  induction k generalizing b v u with
  | zero => exact measurable_const
  | succ k ih => exact measurable_capOrd hr1 fun u' => (measurable_pi_apply _).sub (ih _ _ _)

/-- **Transfer to the tree.** -/
theorem transfer (hr1 : 1 ≤ r) (hL : 0 ≤ L) {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (hG : G.IsRegularOfDegree (n+1)) {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hμ : μ.real (Set.Iic (2 * L)) ≤ Lam / ((n+1 : ℕ):ℝ))
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B)
    (hF0 : ∀ x, 2 * L < x.1 → F x = 0) (k : ℕ) (b b' : Bool) {v u : V} (hvu : G.Adj v u) :
    |∫ W, F (W s(v, u), msg G L r W k b v u, msg G L r W k b' u v) ∂(Measure.pi fun _ => μ)
      - ∫ x, F x ∂μ.prod ((tl μ n L r k b).prod (tl μ n L r k b'))|
      ≤ 2 * B * ((Lam / ((n+1 : ℕ):ℝ)) ^ 2 * Ccoll Lam k) := by
  set P : Measure (Sym2 V → ℝ) := Measure.pi fun _ => μ with hP
  set T := treeLaw μ n k with hT
  have hTp : IsProbabilityMeasure T := by unfold T treeLaw; infer_instance
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0, 0))
  have he : G.Adj (v, u).1 (v, u).2 := hvu
  have hPp : IsProbabilityMeasure P := by unfold P; infer_instance
  set rd : (Sym2 V → ℝ) × (Node n k → ℝ) → Node n k → ℝ := readT G (v, u) (2 * L) with hrd
  have hmp : MeasurePreserving rd (P.prod T) T :=
    measurePreserving_readT (q := n) (R := k) (E := G) (v, u) μ (2 * L)
  set S := toMeasurable T {a | Coll G (v, u) (2 * L) a} with hS
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hSp : T.real S ≤ (Lam / ((n+1 : ℕ):ℝ)) ^ 2 * Ccoll Lam k := by
    rw [measureReal_def, hS, measure_toMeasurable]
    exact coll_prob (q := n) (R := k) (v, u) (Nat.succ_pos n) hG he rfl μ hLam hμ
  set f1 : (Sym2 V → ℝ) → ℝ :=
    fun W => F (W s(v, u), msg G L r W k b v u, msg G L r W k b' u v) with hf1
  set f2 : (Node n k → ℝ) → ℝ :=
    fun a => F (a root0, tmsg L r a k b root0, tmsg L r a k b' root1) with hf2
  have hf1m : Measurable f1 := hF.comp ((measurable_pi_apply _).prodMk
    ((measurable_msg hr1 _ _ _ _).prodMk (measurable_msg hr1 _ _ _ _)))
  have hm3 : Measurable fun a : Node n k → ℝ =>
      (a root0, tmsg L r a k b root0, tmsg L r a k b' root1) :=
    (measurable_pi_apply _).prodMk
      ((measurable_tmsg hr1 _ _ _).prodMk (measurable_tmsg hr1 _ _ _))
  have hf2m : Measurable f2 := hF.comp hm3
  have e1 : ∫ x, F x ∂μ.prod ((tl μ n L r k b).prod (tl μ n L r k b')) = ∫ a, f2 a ∂T := by
    rw [← map_root (q := n) (R := k) μ hr1 k le_rfl b b',
      integral_map hm3.aemeasurable hF.aestronglyMeasurable]
  have e2 : ∫ a, f2 a ∂T = ∫ x, f2 (rd x) ∂P.prod T := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hf2m.aestronglyMeasurable
  have e3 : ∫ W, f1 W ∂P = ∫ x, f1 x.1 ∂P.prod T := by
    have := (measurePreserving_fst (μ := P) (ν := T))
    conv_lhs => rw [← this.map_eq]
    exact integral_map this.measurable.aemeasurable hf1m.aestronglyMeasurable
  have hi1 : Integrable (fun x : (Sym2 V → ℝ) × (Node n k → ℝ) => f1 x.1) (P.prod T) :=
    Integrable.of_bound (hf1m.comp measurable_fst).aestronglyMeasurable B
      (ae_of_all _ fun x => hB _)
  have hi2 : Integrable (fun x => f2 (rd x)) (P.prod T) :=
    Integrable.of_bound (hf2m.comp hmp.measurable).aestronglyMeasurable B
      (ae_of_all _ fun x => hB _)
  rw [e1, e2, e3, ← integral_sub hi1 hi2]
  refine abs_integral_le_integral_abs.trans ?_
  have hpt : ∀ x, |f1 x.1 - f2 (rd x)| ≤ S.indicator (fun _ => 2 * B) (rd x) := by
    rintro ⟨w, z⟩
    by_cases hx : rd (w, z) ∈ S
    · rw [Set.indicator_of_mem hx]
      have h1 := abs_le.1 (hB (w s(v, u), msg G L r w k b v u, msg G L r w k b' u v))
      have h2 := abs_le.1 (hB (rd (w, z) root0, tmsg L r (rd (w, z)) k b root0,
        tmsg L r (rd (w, z)) k b' root1))
      rw [abs_le]
      constructor <;> simp only [hf1, hf2] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have hnc : ¬ Coll G (v, u) (2 * L) (rd (w, z)) := fun h =>
        hx (subset_toMeasurable _ _ h)
      rw [Set.indicator_of_notMem hx]
      have hr0 : rd (w, z) root0 = w s(v, u) := readT_root (E := G) (v, u) (2 * L) w z
      refine le_of_eq (abs_eq_zero.2 (sub_eq_zero.2 ?_))
      simp only [hf1, hf2]
      by_cases ho : IsOpenC (2 * L) (w s(v, u))
      · have hreach : ∀ y : Node n k, y.2.1 = [] → Reach (2 * L) (rd (w, z)) y := fun y hy =>
          (reach_nil hy).2 (by rw [hr0]; exact ho)
        have a0 := tmsg_eq_msg (q := n) (R := k) (e := (v, u)) (Nat.succ_pos n) hG he rfl hr1 hL
          (w := w) (z := z) ho hnc k b root0 (by simp [root0]) (hreach _ rfl)
        have a1 := tmsg_eq_msg (q := n) (R := k) (e := (v, u)) (Nat.succ_pos n) hG he rfl hr1 hL
          (w := w) (z := z) ho hnc k b' root1 (by simp [root1]) (hreach _ rfl)
        rw [hr0]
        change F (_, msg G L r w k b v u, msg G L r w k b' u v) = _
        rw [show tmsg L r (rd (w, z)) k b root0 = msg G L r w k b v u from a0,
          show tmsg L r (rd (w, z)) k b' root1 = msg G L r w k b' u v from a1]
      · have ho' : 2 * L < w s(v, u) := not_le.1 ho
        rw [hF0 _ ho', hF0 _ (by simp only; rw [hr0]; exact ho')]
  have hi3 : Integrable (fun x => S.indicator (fun _ => 2 * B) (rd x)) (P.prod T) :=
    Integrable.of_bound ((measurable_const.indicator hSm).comp hmp.measurable).aestronglyMeasurable
      (2 * B) (ae_of_all _ fun x => by
        by_cases h : rd x ∈ S
        · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (by linarith)]
        · rw [Set.indicator_of_notMem h, norm_zero]; linarith)
  refine (integral_mono (hi1.sub hi2).abs hi3 hpt).trans ?_
  have e4 : ∫ x, S.indicator (fun _ => 2 * B) (rd x) ∂P.prod T = T.real S * (2 * B) := by
    have h := integral_map (μ := P.prod T) hmp.measurable.aemeasurable
      (f := S.indicator fun _ => 2 * B) (measurable_const.indicator hSm).aestronglyMeasurable
    rw [← h, hmp.map_eq, integral_indicator_const _ hSm, smul_eq_mul]
  rw [e4, mul_comm]
  exact mul_le_mul_of_nonneg_left hSp (by linarith)

lemma two_card_edges {n : ℕ} (hG : G.IsRegularOfDegree n) :
    2 * (#G.edgeFinset : ℝ) = Fintype.card V * n := by
  have h := G.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl fun v _ => hG v, sum_const, card_univ, smul_eq_mul] at h
  exact_mod_cast h.symm

/-- Summation over the edges. -/
theorem transfer_sum (hr1 : 1 ≤ r) (hL : 0 ≤ L) {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (hG : G.IsRegularOfDegree (n+1)) {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hμ : μ.real (Set.Iic (2 * L)) ≤ Lam / ((n+1 : ℕ):ℝ))
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B)
    (hF0 : ∀ x, 2 * L < x.1 → F x = 0) (k : ℕ) (b b' : Bool)
    {Φ : (Sym2 V → ℝ) → Sym2 V → ℝ}
    (hΦs : ∀ W v u, F (W s(v, u), msg G L r W k b v u,
      msg G L r W k b' u v) = Φ W s(v, u)) :
    Integrable (fun W => ∑ e ∈ G.edgeFinset, Φ W e) (Measure.pi fun _ => μ) ∧
    |∫ W, ∑ e ∈ G.edgeFinset, Φ W e ∂(Measure.pi fun _ => μ)
      - Fintype.card V * (((n+1 : ℕ):ℝ) / 2
        * ∫ x, F x ∂μ.prod ((tl μ n L r k b).prod (tl μ n L r k b')))|
      ≤ Fintype.card V * (B * Lam ^ 2 * Ccoll Lam k / ((n+1 : ℕ):ℝ)) := by
  have hint : ∀ e ∈ G.edgeFinset, Integrable (fun W => Φ W e) (Measure.pi fun _ => μ) := by
    intro e _
    induction e using Sym2.ind with
    | _ v u =>
      simp_rw [← hΦs]
      exact Integrable.of_bound (hF.comp ((measurable_pi_apply _).prodMk
        ((measurable_msg hr1 _ _ _ _).prodMk (measurable_msg hr1 _ _ _ _)))).aestronglyMeasurable
        B (ae_of_all _ fun _ => hB _)
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  set I := ∫ x, F x ∂μ.prod ((tl μ n L r k b).prod (tl μ n L r k b')) with hI
  have hcard := two_card_edges hG
  have hn : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
  have h1 : (Fintype.card V : ℝ) * (((n+1 : ℕ):ℝ) / 2 * I) = ∑ _e ∈ G.edgeFinset, I := by
    rw [sum_const, nsmul_eq_mul]
    linear_combination -(I / 2) * hcard
  rw [h1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => 2 * B * ((Lam / ((n+1 : ℕ):ℝ)) ^ 2 * Ccoll Lam k))
    fun e he => ?_).trans ?_
  · induction e using Sym2.ind with
    | _ v u =>
      simp_rw [← hΦs]
      exact transfer hr1 hL hG hLam hμ hF hB hF0 k b b' (by simpa using he)
  · rw [sum_const, nsmul_eq_mul]
    refine le_of_eq ?_
    have h2 : (#G.edgeFinset : ℝ) = Fintype.card V * ((n+1 : ℕ):ℝ) / 2 := by linarith
    rw [h2]; field_simp

end transfer

/-! ## The limits on the tree -/

/-- `lim d E[φ(W); W < X + X']` on the tree. -/
theorem tendsto_tree (hr1 : 1 ≤ r) (hs : 0 < s) (hL : 0 ≤ L) {ρ : Measure ℝ}
    (hρ : IsCostLaw s ρ) {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : ContinuousOn φ (Set.Ici 0))
    {B : ℝ} (hB : ∀ x, 0 ≤ x → x ≤ 2 * L → |φ x| ≤ B) (k : ℕ) (b : Bool)
    {S : ℝ → Set ℝ}
    (hS : (∀ c, S c = Set.Iio (min (2*L) c)) ∨ ∀ c, S c = Set.Iic (min (2*L) c)) :
    Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ) * ∫ x, (S (x.2.1 + x.2.2)).indicator φ x.1
        ∂(rsc s ρ (n+1)).prod ((tl (rsc s ρ (n+1)) n L r k b).prod
          (tl (rsc s ρ (n+1)) n L r k b))) atTop
      (𝓝 (∫ x, Phi s φ (ext r s L k b x.1 + ext r s L k b x.2) ∂(gam r).prod (gam r))) := by
  have := isProb_gam hr1
  have hpr := fun n => isProb_rsc hρ (n+1)
  obtain ⟨u, hu, hlaw, hconv⟩ := exists_quantile hr1 hs hL hρ k b
  obtain ⟨C, hC, hmass⟩ := rsc_mass hs hρ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl (by linarith))
  have hSm : MeasurableSet {x : ℝ × ℝ × ℝ | x.1 ∈ S (x.2.1 + x.2.2)} := by
    rcases hS with h | h
    · simp_rw [h]
      exact measurableSet_lt measurable_fst
        (measurable_const.min (measurable_snd.fst.add measurable_snd.snd))
    · simp_rw [h]
      exact measurableSet_le measurable_fst
        (measurable_const.min (measurable_snd.fst.add measurable_snd.snd))
  have hSc : ∀ c, MeasurableSet (S c) := fun c => by
    rcases hS with h | h <;> rw [h]; exacts [measurableSet_Iio, measurableSet_Iic]
  have hSle : ∀ c w, w ∈ S c → w ≤ c := fun c w hw => by
    rcases hS with h | h <;> rw [h] at hw
    exacts [(le_of_lt hw).trans (min_le_right _ _), le_trans hw (min_le_right _ _)]
  set F : ℝ × ℝ × ℝ → ℝ := fun x => (S (x.2.1 + x.2.2)).indicator φ x.1 with hF
  have hFm : Measurable F := by
    have : F = {x : ℝ × ℝ × ℝ | x.1 ∈ S (x.2.1 + x.2.2)}.indicator fun x => φ x.1 := by
      ext x
      by_cases h : x.1 ∈ S (x.2.1 + x.2.2)
      · simp only [hF]
        rw [Set.indicator_of_mem h, Set.indicator_of_mem
          (s := {x : ℝ × ℝ × ℝ | x.1 ∈ S (x.2.1 + x.2.2)}) h]
      · simp only [hF]
        rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (s := {x : ℝ × ℝ × ℝ | x.1 ∈ S (x.2.1 + x.2.2)}) h]
    rw [this]; exact (hφm.comp measurable_fst).indicator hSm
  have hinner : ∀ n (c : ℝ), c ≤ 2 * L →
      ∀ᵐ w ∂rsc s ρ (n+1), ‖(S c).indicator φ w‖ ≤ (Set.Iic (2*L)).indicator (fun _ => B) w := by
    intro n c hc
    filter_upwards [rsc_ae_nonneg hρ (n+1)] with w hw
    by_cases h : w ∈ S c
    · have h1 := (hSle c w h).trans hc
      rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_Iic.2 h1)]
      exact hB w hw h1
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hB0) _
  have huL : ∀ n t t', u n t + u n t' ≤ 2 * L := fun n t t' => by
    linarith [(hu n).hi t, (hu n).hi t']
  -- integration over the cost first
  have hfub : ∀ n : ℕ, ∫ x, F x ∂(rsc s ρ (n+1)).prod ((tl (rsc s ρ (n+1)) n L r k b).prod
          (tl (rsc s ρ (n+1)) n L r k b))
      = ∫ x, ∫ w, (S (u n x.1 + u n x.2)).indicator φ w ∂rsc s ρ (n+1)
          ∂(gam r).prod (gam r) := by
    intro n
    have hun := (hu n).meas
    have hmp : Measurable fun x : ℝ × ℝ => (u n x.1, u n x.2) :=
      (hun.comp measurable_fst).prodMk (hun.comp measurable_snd)
    have hlaw2 : (tl (rsc s ρ (n+1)) n L r k b).prod (tl (rsc s ρ (n+1)) n L r k b)
        = ((gam r).prod (gam r)).map fun x : ℝ × ℝ => (u n x.1, u n x.2) := by
      rw [hlaw n, Measure.map_prod_map _ _ hun hun]; rfl
    have hlaw3 : (rsc s ρ (n+1)).prod (((gam r).prod (gam r)).map
          fun x : ℝ × ℝ => (u n x.1, u n x.2))
        = ((rsc s ρ (n+1)).prod ((gam r).prod (gam r))).map
          fun y => (y.1, (u n y.2.1, u n y.2.2)) := by
      conv_lhs => rw [← Measure.map_id (μ := rsc s ρ (n+1))]
      rw [Measure.map_prod_map _ _ measurable_id hmp]; rfl
    have hm3 : Measurable fun y : ℝ × ℝ × ℝ => (y.1, (u n y.2.1, u n y.2.2)) :=
      measurable_fst.prodMk (hmp.comp measurable_snd)
    rw [hlaw2, hlaw3, integral_map hm3.aemeasurable hFm.aestronglyMeasurable]
    refine integral_prod_symm _ (Integrable.of_bound (hFm.comp hm3).aestronglyMeasurable B ?_)
    have h1 := Measure.quasiMeasurePreserving_fst (μ := rsc s ρ (n+1))
      (ν := (gam r).prod (gam r)) |>.ae (rsc_ae_nonneg hρ (n+1))
    filter_upwards [h1] with y hy
    change ‖(S (u n y.2.1 + u n y.2.2)).indicator φ y.1‖ ≤ B
    by_cases h : y.1 ∈ S (u n y.2.1 + u n y.2.2)
    · rw [Set.indicator_of_mem h]; exact hB _ hy ((hSle _ _ h).trans (huL n _ _))
    · rw [Set.indicator_of_notMem h, norm_zero]; exact hB0
  refine Tendsto.congr (f₁ := fun n : ℕ => ∫ x, ((n+1 : ℕ):ℝ)
    * ∫ w, (S (u n x.1 + u n x.2)).indicator φ w ∂rsc s ρ (n+1) ∂(gam r).prod (gam r))
    (fun n => (integral_const_mul _ _).trans
      (congrArg (fun y => ((n+1 : ℕ):ℝ) * y) (hfub n).symm)) ?_
  have f1 := Measure.quasiMeasurePreserving_fst (μ := gam r) (ν := gam r) |>.ae hconv
  have f2 := Measure.quasiMeasurePreserving_snd (μ := gam r) (ν := gam r) |>.ae hconv
  refine tendsto_integral_of_dominated_convergence (fun _ => B * (C * (2 * L) ^ s))
    (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun x => ?_) ?_
  · have hm : StronglyMeasurable fun y : (ℝ × ℝ) × ℝ =>
        (S (u n y.1.1 + u n y.1.2)).indicator φ y.2 := by
      have hun := (hu n).meas
      exact (hFm.comp (measurable_snd.prodMk ((hun.comp measurable_fst.fst).prodMk
        (hun.comp measurable_fst.snd)))).stronglyMeasurable
    exact (hm.integral_prod_right (ν := rsc s ρ (n+1))).aestronglyMeasurable.const_mul _
  · have hn : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
    rw [norm_mul, Real.norm_of_nonneg hn.le]
    have h1 := norm_integral_le_of_norm_le ((integrable_const B).indicator measurableSet_Iic)
      (hinner n _ (huL n x.1 x.2))
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul] at h1
    have h2 := hmass (n+1) (2 * L) (Nat.succ_pos n) (by linarith)
    calc _ ≤ ((n+1 : ℕ):ℝ) * ((C * (2 * L) ^ s / ((n+1 : ℕ):ℝ)) * B) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hn.le
          exact mul_le_mul_of_nonneg_right h2 hB0
      _ = _ := by field_simp
  · filter_upwards [f1, f2] with x h1 h2
    have h3 := tendsto_edge hs hρ hφm hφ (K := 2 * L) (B := B) hB
      (S := fun d => S (u (d-1) x.1 + u (d-1) x.2)) (c := fun d => u (d-1) x.1 + u (d-1) x.2)
      ((h1.add h2).comp (tendsto_sub_atTop_nat 1)) (fun d => huL _ _ _)
      (fun d => by
        have := huL (d-1) x.1 x.2
        rcases hS with h | h <;> simp only [h, min_eq_right this]
        · exact Or.inl trivial
        · exact Or.inr trivial)
    refine ((tendsto_add_atTop_iff_nat 1).2 h3).congr fun n => ?_
    simp only [Nat.add_sub_cancel]

/-- `lim d E[X; W ≤ 2L] = (2L)^s E X`. -/
theorem tendsto_tree_mean (hr1 : 1 ≤ r) (hs : 0 < s) (hL : 0 ≤ L) {ρ : Measure ℝ}
    (hρ : IsCostLaw s ρ) (k : ℕ) (b : Bool) :
    Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ) * ∫ x, (Set.Iic (2*L)).indicator
        (fun _ => max (-(2*L)) (min (2*L) (x.2.1 + x.2.2))) x.1
        ∂(rsc s ρ (n+1)).prod ((tl (rsc s ρ (n+1)) n L r k b).prod
          (tl (rsc s ρ (n+1)) n L r k b))) atTop
      (𝓝 ((2*L)^s * (2 * ∫ t, ext r s L k b t ∂gam r))) := by
  have := isProb_gam hr1
  have hpr := fun n => isProb_rsc hρ (n+1)
  obtain ⟨u, hu, hlaw, hconv⟩ := exists_quantile hr1 hs hL hρ k b
  have hmean : Tendsto (fun n => ∫ t, u n t ∂gam r) atTop (𝓝 (∫ t, ext r s L k b t ∂gam r)) :=
    tendsto_integral_of_dominated_convergence (fun _ => L)
      (fun n => (hu n).meas.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun t => abs_le.2 ⟨(hu n).lo t, (hu n).hi t⟩) hconv
  have hmass := tendsto_mass hs hρ (S := fun _ => Set.Iic (2*L)) (c := fun _ => 2*L)
    (c₀ := 2 * L) (K := 2 * L) tendsto_const_nhds (fun _ => le_rfl) (fun _ => Or.inr rfl)
  rw [ppow_of_nonneg (by linarith)] at hmass
  refine (hmass.mul (hmean.const_mul 2)).congr fun n => ?_
  have hun := (hu n).meas
  have hpt := isProb_tl (ρ := rsc s ρ (n+1)) (D := n) (L := L) hr1 k b
  set m := tl (rsc s ρ (n+1)) n L r k b with hm
  have hclip : Measurable fun x : ℝ × ℝ => max (-(2*L)) (min (2*L) (x.1 + x.2)) := by fun_prop
  have e1 : ∫ x, (Set.Iic (2*L)).indicator
        (fun _ => max (-(2*L)) (min (2*L) (x.2.1 + x.2.2))) x.1 ∂(rsc s ρ (n+1)).prod (m.prod m)
      = (rsc s ρ (n+1)).real (Set.Iic (2*L))
        * ∫ y, max (-(2*L)) (min (2*L) (y.1 + y.2)) ∂m.prod m := by
    rw [← integral_indicator_one measurableSet_Iic, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : x.1 ∈ Set.Iic (2*L) <;> simp [h]
  have hi : Integrable (u n) (gam r) := Integrable.of_bound hun.aestronglyMeasurable L
    (ae_of_all _ fun t => abs_le.2 ⟨(hu n).lo t, (hu n).hi t⟩)
  have e2 : ∫ y, max (-(2*L)) (min (2*L) (y.1 + y.2)) ∂m.prod m = 2 * ∫ t, u n t ∂gam r := by
    have hlaw2 : m.prod m = ((gam r).prod (gam r)).map fun x : ℝ × ℝ => (u n x.1, u n x.2) := by
      rw [hm, hlaw n, Measure.map_prod_map _ _ hun hun]; rfl
    have hmp : Measurable fun x : ℝ × ℝ => (u n x.1, u n x.2) :=
      (hun.comp measurable_fst).prodMk (hun.comp measurable_snd)
    rw [hlaw2, integral_map hmp.aemeasurable hclip.aestronglyMeasurable]
    have : ∀ x : ℝ × ℝ, max (-(2*L)) (min (2*L) (u n x.1 + u n x.2)) = u n x.1 + u n x.2 := by
      intro x
      rw [min_eq_right (by linarith [(hu n).hi x.1, (hu n).hi x.2]),
        max_eq_right (by linarith [(hu n).lo x.1, (hu n).lo x.2])]
    simp_rw [this]
    rw [integral_add (hi.comp_fst _) (hi.comp_snd _), integral_fun_fst, integral_fun_snd]
    simp; ring
  rw [e1, e2]; ring

end Tours
