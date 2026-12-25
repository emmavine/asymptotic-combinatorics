module

public import HyperTours.Layer.Harris
public import HyperTours.Prob.Cond
public import HyperTours.Join.FewStepTheorem
public import HyperTours.Join.FreshAux
public import HyperTours.Skeleton

/-!
# `LayerStep` (article, Lemma 6.3)

Instead of the coupling of Lemma 4.1 (3), all the required properties of the completion are
gathered in a decreasing event, and Harris' inequality transfers it from the conditioned marks
to the independent ones.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace HyperTours
namespace Layer

open Tours Join

variable {d : ℕ}

lemma card_parNb_le (f : Sym2 (Cube d)) : #(parNb f) ≤ d := by
  unfold parNb
  refine (card_erase_le).trans ?_
  refine card_image_le.trans ?_
  simp

lemma adj_flipAt (i : Fin d) {x y : Cube d} (h : (Q d).Adj x y) :
    (Q d).Adj (flipAt i x) (flipAt i y) := by
  change #{j | flipAt i x j ≠ flipAt i y j} = 1
  refine Eq.trans (congrArg card (filter_congr fun (j : Fin d) _ => ?_)) h
  · unfold flipAt
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, ne_eq, Bool.not_inj_iff]
    · simp only [Function.update_of_ne hj]

lemma parNb_edge {e f : Sym2 (Cube d)} (h : f ∈ parNb e) (he : e ∈ (Q d).edgeSet) :
    f ∈ (Q d).edgeSet := by
  obtain ⟨-, hi⟩ := mem_erase.1 h
  obtain ⟨i, -, rfl⟩ := mem_image.1 hi
  induction e using Sym2.ind with
  | _ x y => exact adj_flipAt i he

/-- The probability that an edge is crowded. -/
lemma crowded_le (f : Sym2 (Cube d)) {t h θ : ℝ} (h0 : 0 ≤ h) (d1 : (1:ℝ) ≤ d)
    (ht : t = (d:ℝ) ^ (2 * θ)) (hh : (d:ℝ) * h = (d:ℝ) ^ θ)
    (big : Real.exp 2 ≤ (d:ℝ) ^ θ) :
    (marks d).real {Y | t < ({e' | e' ∈ parNb f ∧ Y e' ≤ h}.ncard : ℝ)} ≤ Real.exp (-t) := by
  classical
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have : IsProbabilityMeasure (marks d) := by unfold marks; infer_instance
  have x0 : (0:ℝ) < d := by linarith
  have t0 : 0 ≤ t := by rw [ht]; exact Real.rpow_nonneg x0.le _
  set k := ⌊t⌋₊ + 1 with hk
  have tk : t ≤ k := by
    have := Nat.lt_floor_add_one t
    rw [hk]; push_cast; linarith
  have sub : {Y : Sym2 (Cube d) → ℝ | t < ({e' | e' ∈ parNb f ∧ Y e' ≤ h}.ncard : ℝ)}
      ⊆ ⋃ T ∈ (parNb f).powersetCard k, Set.pi (T : Set (Sym2 (Cube d))) fun _ => Set.Iic h := by
    intro Y hY
    have e : {e' | e' ∈ parNb f ∧ Y e' ≤ h} = ↑((parNb f).filter fun e' => Y e' ≤ h) := by
      rw [coe_filter]
    rw [Set.mem_setOf_eq, e, Set.ncard_coe_finset] at hY
    have kc : k ≤ #((parNb f).filter fun e' => Y e' ≤ h) := by
      rw [hk]
      exact Nat.succ_le_of_lt ((Nat.floor_lt t0).2 hY)
    obtain ⟨T, Ts, Tc⟩ := exists_subset_card_eq kc
    refine Set.mem_biUnion (mem_powersetCard.2 ⟨Ts.trans (filter_subset _ _), Tc⟩) ?_
    exact fun e' he' => (mem_filter.1 (Ts he')).2
  have p1 : (expMeasure 1).real (Set.Iic h) ≤ h := by
    rw [exp_Iic h0]
    linarith [Real.add_one_le_exp (-h)]
  have one : ∀ T ∈ (parNb f).powersetCard k,
      (marks d).real (Set.pi (T : Set (Sym2 (Cube d))) fun _ => Set.Iic h) ≤ h ^ k := by
    intro T hT
    have e : Set.pi (T : Set (Sym2 (Cube d))) (fun _ => Set.Iic h)
        = Set.pi Set.univ fun e => if e ∈ T then Set.Iic h else Set.univ := by
      ext Y
      simp only [Set.mem_pi, mem_coe, Set.mem_univ, true_implies]
      exact forall_congr' fun e => by split <;> simp [*]
    have v : (marks d).real (Set.pi (T : Set (Sym2 (Cube d))) fun _ => Set.Iic h)
        = (expMeasure 1).real (Set.Iic h) ^ k := by
      rw [e]
      unfold marks
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, ← (mem_powersetCard.1 hT).2,
        ← prod_const]
      rw [← prod_subset (subset_univ T) fun x _ hx => by rw [if_neg hx, measure_univ, ENNReal.toReal_one]]
      exact prod_congr rfl fun x hx => by rw [if_pos hx, measureReal_def]
    rw [v]
    exact pow_le_pow_left₀ measureReal_nonneg p1 k
  have total : (marks d).real {Y | t < ({e' | e' ∈ parNb f ∧ Y e' ≤ h}.ncard : ℝ)}
      ≤ ((d:ℝ) ^ θ) ^ k / k.factorial := by
    refine (measureReal_mono sub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (sum_le_card_nsmul _ _ _ one).trans ?_
    rw [nsmul_eq_mul, card_powersetCard, ← hh, mul_pow, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 _)
    refine (Nat.choose_le_pow_div k _).trans ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast card_parNb_le f) _) (Nat.cast_nonneg _)
  refine total.trans ?_
  have k0 : (0:ℝ) < k := by rw [hk]; positivity
  have fac : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have st : (k:ℝ) ^ k / k.factorial ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp _ k0.le k
  set D := (d:ℝ) ^ θ with hD
  have D0 : 0 < D := Real.rpow_pos_of_pos x0 _
  have Dk : D ^ 2 ≤ k := by
    have : D ^ 2 = t := by
      rw [ht, hD, ← Real.rpow_mul_natCast x0.le]; congr 1; push_cast; ring
    rw [this]; exact tk
  have q : Real.exp 1 * D / k ≤ Real.exp (-1) := by
    rw [div_le_iff₀ k0]
    have h1 : Real.exp 1 = Real.exp (-1) * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have h2 : Real.exp 2 * D ≤ D ^ 2 := by
      rw [_root_.sq]; exact mul_le_mul_of_nonneg_right big D0.le
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2.trans Dk) (Real.exp_pos _).le
  have h3 : D ^ k / k.factorial ≤ (Real.exp 1 * D / k) ^ k := by
    have e : D ^ k / k.factorial = (D / k) ^ k * ((k:ℝ) ^ k / k.factorial) := by
      rw [div_pow]
      have : (k:ℝ) ^ k ≠ 0 := (pow_pos k0 _).ne'
      field_simp
    have e2 : (Real.exp 1 * D / k) ^ k = (D / k) ^ k * Real.exp k := by
      rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm]
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left st (pow_nonneg (div_nonneg D0.le k0.le) _)
  refine h3.trans ((pow_le_pow_left₀ (by positivity) q k).trans ?_)
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by linarith)

/-- In a `2`-factor, a short cycle contains an edge which is neither cheap nor reserved. -/
lemma numShort_le (P : Params) {R N : Finset (Sym2 (Cube d))} {Y : Sym2 (Cube d) → ℝ}
    (two : IsTwoFactor (Q d) (N ∪ R)) (hB : Y ∈ noShort P d R) :
    numShort (N ∪ R) (P.ℓ d) ≤ #(N.filter fun e => P.h0 d < Y e) := by
  classical
  set M := N ∪ R with hM
  have key : ∀ K : {K : (gr M).ConnectedComponent // K.supp.ncard ≤ P.ℓ d},
      ∃ e ∈ N.filter (fun e => P.h0 d < Y e), ∃ v ∈ e, (gr M).connectedComponentMk v = K.1 := by
    rintro ⟨K, hK⟩
    by_contra no
    obtain ⟨v, hv⟩ : ∃ v, (gr M).connectedComponentMk v = K := K.exists_rep
    have vK : v ∈ K.supp := hv
    have nb : ((gr M).neighborSet v).Nonempty := by
      obtain ⟨e, he⟩ := card_pos.1 (show 0 < #{e ∈ M | v ∈ e} by rw [two.2 v]; norm_num)
      rw [mem_filter] at he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 he.2
      exact ⟨w, gE_adj.2 ⟨he.1, ne_of_mem two.1 he.1⟩⟩
    obtain ⟨p, pc, pv⟩ := (isCycles_of_twoFactor two).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      vK nb
    set G := SimpleGraph.fromEdgeSet {e | e ∈ (Q d).edgeSet ∧ (e ∈ R ∨ Y e ≤ P.h0 d)} with hG
    have inG : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have adj : (gr M).Adj x y := p.adj_of_mem_edges he
        have xy : s(x, y) ∈ M := (gE_adj.1 adj).1
        have xK : x ∈ K.supp := by
          rw [← pv]
          exact p.mem_verts_toSubgraph.2 (p.fst_mem_support_of_mem_edges he)
        rw [hG, SimpleGraph.edgeSet_fromEdgeSet]
        refine ⟨⟨two.1 _ xy, ?_⟩, adj.ne⟩
        rcases mem_union.1 xy with h | h
        · by_cases c : Y s(x, y) ≤ P.h0 d
          · exact Or.inr c
          · exact absurd ⟨s(x, y), mem_filter.2 ⟨h, not_le.1 c⟩, x, Sym2.mem_mk_left _ _, xK⟩ no
        · exact Or.inl h
    have long := hB v (p.transfer G inG) (pc.transfer inG)
    rw [SimpleGraph.Walk.length_transfer] at long
    have len : p.length = K.supp.ncard := by
      have e : K.supp = (p.support.tail.toFinset : Set (Cube d)) := by
        rw [← pv]
        ext x
        rw [SimpleGraph.Walk.verts_toSubgraph, Set.mem_setOf_eq, mem_coe, List.mem_toFinset]
        constructor
        · intro hx
          rcases (SimpleGraph.Walk.mem_support_iff p).1 hx with rfl | h
          · exact p.end_mem_tail_support pc.not_nil
          · exact h
        · exact List.mem_of_mem_tail
      rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup pc.support_nodup, List.length_tail,
        SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
    omega
  choose f fm v vf vK using key
  have inj : Function.Injective f := by
    intro K K' h
    have h1 : v K ∈ f K := vf K
    have h2 : v K' ∈ f K := h ▸ vf K'
    have same : (gr M).connectedComponentMk (v K) = (gr M).connectedComponentMk (v K') := by
      by_cases c : v K = v K'
      · rw [c]
      · have e := (Sym2.mem_and_mem_iff c).1 ⟨h1, h2⟩
        have eN := (mem_filter.1 (fm K)).1
        rw [e] at eN
        have adj : (gr M).Adj (v K) (v K') := gE_adj.2 ⟨mem_union_left _ eN, c⟩
        exact SimpleGraph.ConnectedComponent.sound adj.reachable
    exact Subtype.ext ((vK K).symm.trans (same.trans (vK K')))
  unfold numShort
  have : Fintype {K : (gr M).ConnectedComponent // K.supp.ncard ≤ P.ℓ d} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_le_of_injective (β := N.filter fun e => P.h0 d < Y e)
    (fun K => ⟨f K, fm K⟩) fun a b h => inj (congrArg Subtype.val h)
  rwa [Fintype.card_coe] at h

theorem layerStep : LayerStep := by
  intro comp s μ P hs hP hμ ε hε
  obtain ⟨L0, hL0, hcomp⟩ := comp s μ P hs hP hμ ε hε
  set K0 := max (beta s μ + ε) 0 with hK0
  set C := L0 ^ (P.a - 1) * K0 with hC
  have L00 : 0 < L0 := by linarith
  have C0 : 0 ≤ C := mul_nonneg (Real.rpow_nonneg L00.le _) (le_max_right _ _)
  refine ⟨C, fun δ hδ => ?_⟩
  obtain ⟨Cc, _, hcond⟩ := cond_bounds P hP
  have a1 := hP.a1
  have θ0 : 0 < P.θ := by
    unfold Params.θ; have := hP.ρ0; positivity
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have tail : ∀ᶠ d : ℕ in atTop,
      (d:ℝ) ^ (P.τ + 6) * Real.exp (-1 * (d:ℝ) ^ (2 * P.θ)) ≤ δ / 2 :=
    ((tendsto_pow_exp one_pos (mul_pos two_pos θ0)).comp cast).eventually_le_const (half_pos hδ)
  filter_upwards [hcomp (δ / 2) (half_pos hδ), hcond, tail, cast.eventually_ge_atTop C,
    cast.eventually_ge_atTop 2, cast.eventually (ev_pos (C := Real.exp 2) θ0)]
    with d hd hc htail dC d2 dθ
  intro R hR
  classical
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have : IsProbabilityMeasure (marks d) := by unfold marks; infer_instance
  have d1 : (1:ℝ) ≤ d := by linarith
  have x0 : (0:ℝ) < d := by linarith
  set V : ℝ := 2 ^ d with hV
  have V0 : 0 < V := by positivity
  set h := P.h0 d with hh
  have h00 : 0 ≤ h := Real.rpow_nonneg x0.le _
  have dh : (d:ℝ) * h = (d:ℝ) ^ P.θ := by
    rw [hh]
    unfold Params.h0
    nth_rewrite 1 [← Real.rpow_one (d:ℝ)]
    rw [← Real.rpow_add x0]; congr 1; ring
  -- the decreasing event
  set good : Finset (Sym2 (Cube d)) → (Sym2 (Cube d) → ℝ) → Prop := fun N Y =>
    Disjoint N R ∧ IsTwoFactor (Q d) (N ∪ R) ∧
    ∑ e ∈ N, dcost P s L0 d Y e ≤ (beta s μ + ε) * 2 ^ d ∧
    (numShort (N ∪ R) (P.ℓ d) : ℝ) ≤ V * (d:ℝ) ^ (-P.τ - 5) ∧
    (#(N.filter fun e => h < Y e) : ℝ) ≤ V * (d:ℝ) ^ (-P.τ - 5) with hgood
  set A : Set (Sym2 (Cube d) → ℝ) := {Y | ∃ N, good N Y} with hA
  have wt_mono : ∀ e, Monotone fun Y : Sym2 (Cube d) → ℝ => wt s d Y e := by
    intro e Y Y' hY
    exact Real.rpow_le_rpow (mul_nonneg x0.le (le_max_right _ _))
      (mul_le_mul_of_nonneg_left (max_le_max (hY e) le_rfl) x0.le) (one_div_pos.2 hs).le
  have wt0 : ∀ (Y : Sym2 (Cube d) → ℝ) e, 0 ≤ wt s d Y e := fun Y e =>
    Real.rpow_nonneg (mul_nonneg x0.le (le_max_right _ _)) _
  have dc_mono : ∀ e, Monotone fun Y : Sym2 (Cube d) → ℝ => dcost P s L0 d Y e := by
    intro e Y Y' hY
    exact max_le_max (wt_mono e hY) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (wt0 _ _) (wt_mono e hY) (by linarith))
      (Real.rpow_nonneg L00.le _))
  have dc_meas : ∀ e, Measurable fun Y : Sym2 (Cube d) → ℝ => dcost P s L0 d Y e := by
    intro e
    have w : Measurable fun Y : Sym2 (Cube d) → ℝ => wt s d Y e :=
      (((measurable_pi_apply e).max measurable_const).const_mul _).pow_const _
    exact w.max ((w.pow_const _).const_mul _)
  have down : ∀ Y Y' : Sym2 (Cube d) → ℝ, Y ≤ Y' → Y' ∈ A → Y ∈ A := by
    rintro Y Y' hY ⟨N, g1, g2, g3, g4, g5⟩
    refine ⟨N, g1, g2, (sum_le_sum fun e _ => dc_mono e hY).trans g3, g4, ?_⟩
    refine le_trans ?_ g5
    refine Nat.cast_le.2 (card_le_card fun e he => ?_)
    rw [mem_filter] at he ⊢
    exact ⟨he.1, lt_of_lt_of_le he.2 (hY e)⟩
  have Am : MeasurableSet A := by
    have e : A = ⋃ N : Finset (Sym2 (Cube d)), {Y | good N Y} := by
      ext Y; simp only [hA, Set.mem_setOf_eq, Set.mem_iUnion]
    rw [e]
    refine MeasurableSet.iUnion fun N => ?_
    have count : Measurable fun Y : Sym2 (Cube d) → ℝ => (#(N.filter fun e => h < Y e) : ℝ) := by
      have e : (fun Y : Sym2 (Cube d) → ℝ => (#(N.filter fun e => h < Y e) : ℝ))
          = fun Y => ∑ e ∈ N, if h < Y e then (1:ℝ) else 0 := by
        funext Y
        rw [sum_boole]
      rw [e]
      exact Finset.measurable_sum _ fun e _ =>
        Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply e))
          measurable_const measurable_const
    simp only [hgood, Set.setOf_and]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((measurableSet_le (Finset.measurable_sum _ fun e _ => dc_meas e) measurable_const).inter
        ((MeasurableSet.const _).inter (measurableSet_le count measurable_const))))
  set B := noShort P d R with hB
  have Bm : MeasurableSet B := by
    rw [hB, noShort_eq]; exact measurableSet_allBroken _ _ _
  have up : ∀ Y Y' : Sym2 (Cube d) → ℝ, Y ≤ Y' → Y ∈ B → Y' ∈ B := by
    intro Y Y' hY hYB v w hw
    have le : SimpleGraph.fromEdgeSet {e | e ∈ (Q d).edgeSet ∧ (e ∈ R ∨ Y' e ≤ P.h0 d)}
        ≤ SimpleGraph.fromEdgeSet {e | e ∈ (Q d).edgeSet ∧ (e ∈ R ∨ Y e ≤ P.h0 d)} :=
      SimpleGraph.fromEdgeSet_mono fun e he => ⟨he.1, he.2.imp_right (le_trans (hY e))⟩
    have := hYB v (w.mapLe le) (hw.mapLe le)
    simpa using this
  have Bpos := (hc R hR).1
  have condApply : ∀ T : Set (Sym2 (Cube d) → ℝ),
      (condMarks P d R).real T = ((marks d).real B)⁻¹ * (marks d).real (B ∩ T) := by
    intro T
    unfold condMarks
    rw [measureReal_def, cond_apply Bm, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  -- under `ℬ` the completion lies in the decreasing event
  set bad := {Y : Sym2 (Cube d) → ℝ | ¬ ∃ M : Finset (Sym2 (Cube d)),
      Disjoint M R ∧ IsTwoFactor (Q d) (M ∪ R) ∧
      ∑ e ∈ M, dcost P s L0 d Y e ≤ (beta s μ + ε) * 2 ^ d} with hbad
  have expensive_bound : ∀ (N : Finset (Sym2 (Cube d))) (Y : Sym2 (Cube d) → ℝ),
      ∑ e ∈ N, dcost P s L0 d Y e ≤ (beta s μ + ε) * 2 ^ d →
      ∑ e ∈ N, wt s d Y e ^ P.a ≤ C * V ∧
        (#(N.filter fun e => h < Y e) : ℝ) ≤ V * (d:ℝ) ^ (-P.τ - 5) := by
    intro N Y hN
    have h1 : ∑ e ∈ N, wt s d Y e ^ P.a ≤ C * V := by
      have each : ∀ e ∈ N, wt s d Y e ^ P.a ≤ L0 ^ (P.a - 1) * dcost P s L0 d Y e := by
        intro e _
        have h2 : L0 ^ (1 - P.a) * wt s d Y e ^ P.a ≤ dcost P s L0 d Y e := le_max_right _ _
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg L00.le (P.a - 1))
        rwa [← mul_assoc, ← Real.rpow_add L00, show P.a - 1 + (1 - P.a) = 0 by ring,
          Real.rpow_zero, one_mul] at h3
      refine (sum_le_sum each).trans ?_
      rw [← mul_sum, hC, mul_assoc]
      refine mul_le_mul_of_nonneg_left (hN.trans ?_) (Real.rpow_nonneg L00.le _)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) V0.le
    refine ⟨h1, ?_⟩
    set w := (d:ℝ) ^ (P.a * P.θ / s) with hw
    have w0 : 0 < w := Real.rpow_pos_of_pos x0 _
    have each : ∀ e ∈ N.filter (fun e => h < Y e), w ≤ wt s d Y e ^ P.a := by
      intro e he
      have lt := (mem_filter.1 he).2
      have h2 : (d:ℝ) ^ P.θ ≤ (d:ℝ) * max (Y e) 0 := by
        rw [← dh]
        exact mul_le_mul_of_nonneg_left (lt.le.trans (le_max_left _ _)) x0.le
      have h3 := Real.rpow_le_rpow (Real.rpow_nonneg x0.le _) h2
        (show 0 ≤ P.a / s from div_nonneg (by linarith) hs.le)
      rw [← Real.rpow_mul x0.le] at h3
      unfold wt
      rw [← Real.rpow_mul (mul_nonneg x0.le (le_max_right _ _)), hw,
        show P.a * P.θ / s = P.θ * (P.a / s) by ring,
        show 1 / s * P.a = P.a / s by ring]
      exact h3
    have h4 := card_nsmul_le_sum (N.filter fun e => h < Y e) (fun e => wt s d Y e ^ P.a) w each
    rw [nsmul_eq_mul] at h4
    have h5 := h4.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun e _ _ => Real.rpow_nonneg (wt0 _ _) _).trans h1)
    have h6 : C * V ≤ V * (d:ℝ) ^ (-P.τ - 5) * w := by
      have h7 : (d:ℝ) ≤ (d:ℝ) ^ (-P.τ - 5) * w := by
        rw [hw, ← Real.rpow_add x0]
        nth_rewrite 1 [← Real.rpow_one (d:ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le d1 (by linarith [hP.aθ])
      have h8 := mul_le_mul_of_nonneg_right (dC.trans h7) V0.le
      linarith [show (d:ℝ) ^ (-P.τ - 5) * w * V = V * (d:ℝ) ^ (-P.τ - 5) * w by ring]
    exact le_of_mul_le_mul_right (h5.trans h6) w0
  have Abig : 1 - δ / 2 ≤ (marks d).real A := by
    have cp : IsProbabilityMeasure (condMarks P d R) := by
      unfold condMarks
      exact cond_isProbabilityMeasure (fun e => by
        rw [measureReal_def, ← hB, e] at Bpos; simp at Bpos)
    have zero : (condMarks P d R).real Bᶜ = 0 := by
      rw [condApply, Set.inter_compl_self, measureReal_empty, mul_zero]
    have cover : Set.univ ⊆ (B ∩ A) ∪ bad ∪ Bᶜ := by
      intro Y _
      by_cases yB : Y ∈ B
      swap
      · exact Or.inr yB
      by_cases yb : Y ∈ bad
      · exact Or.inl (Or.inr yb)
      refine Or.inl (Or.inl ⟨yB, ?_⟩)
      obtain ⟨N, n1, n2, n3⟩ := not_not.1 yb
      have ex := (expensive_bound N Y n3).2
      refine ⟨N, n1, n2, n3, ?_, ex⟩
      exact le_trans (by exact_mod_cast numShort_le P n2 yB) ex
    have h1 := (measureReal_mono (μ := condMarks P d R) cover (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    rw [probReal_univ, zero, add_zero] at h1
    have h2 : (condMarks P d R).real bad ≤ δ / 2 := hd R hR
    have h3 : (condMarks P d R).real (B ∩ A) ≤ (marks d).real A := by
      rw [condApply, ← Set.inter_assoc, Set.inter_self, Set.inter_comm, inv_mul_le_iff₀ Bpos]
      exact harris_events (expMeasure 1) A B Am Bm down up
    linarith
  -- the crowded edges
  set Crow : Sym2 (Cube d) → Set (Sym2 (Cube d) → ℝ) := fun f =>
    {Y | (d:ℝ) ^ (2 * P.θ) < ({e' | e' ∈ parNb f ∧ Y e' ≤ h}.ncard : ℝ)} with hCrow
  have CrowM : ∀ f, MeasurableSet (Crow f) := by
    intro f
    have e : (fun Y : Sym2 (Cube d) → ℝ => ({e' | e' ∈ parNb f ∧ Y e' ≤ h}.ncard : ℝ))
        = fun Y => ∑ e' ∈ parNb f, if Y e' ≤ h then (1:ℝ) else 0 := by
      funext Y
      rw [sum_boole, ← Set.ncard_coe_finset, coe_filter]
    have m : Measurable fun Y : Sym2 (Cube d) → ℝ =>
        ({e' | e' ∈ parNb f ∧ Y e' ≤ h}.ncard : ℝ) := by
      rw [e]
      exact Finset.measurable_sum _ fun e' _ => Measurable.ite
        (measurableSet_le (measurable_pi_apply e') measurable_const)
        measurable_const measurable_const
    exact measurableSet_lt measurable_const m
  set E := (Q d).edgeFinset with hE
  set X : (Sym2 (Cube d) → ℝ) → ℝ := fun Y => ∑ f ∈ E, (Crow f).indicator 1 Y with hX
  have Xm : Measurable X := Finset.measurable_sum _ fun f _ => measurable_one.indicator (CrowM f)
  have Xi : Integrable X (marks d) := integrable_finsetSum _ fun f _ =>
    (integrable_const (1:ℝ)).indicator (CrowM f)
  set τ5 := V * (d:ℝ) ^ (-P.τ - 5) with hτ5
  have τ50 : 0 < τ5 := mul_pos V0 (Real.rpow_pos_of_pos x0 _)
  have crowd : (marks d).real {Y | τ5 ≤ X Y} ≤ δ / 2 := by
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := marks d) (f := X)
      (ae_of_all _ fun Y => sum_nonneg fun f _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      Xi τ5
    have EX : ∫ Y, X Y ∂marks d ≤ (V * d) * Real.exp (-(d:ℝ) ^ (2 * P.θ)) := by
      have h1 : ∫ Y, X Y ∂marks d = ∑ f ∈ E, (marks d).real (Crow f) := by
        simp only [hX]
        rw [integral_finsetSum _ fun f _ => ?_]
        swap
        · exact (integrable_const (1:ℝ)).indicator (CrowM f)
        exact sum_congr rfl fun f _ => integral_indicator_one (CrowM f)
      rw [h1]
      refine (sum_le_card_nsmul E _ _ fun f _ => crowded_le (θ := P.θ) f h00 d1 rfl dh dθ).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [hV, hE]; exact_mod_cast card_edges_le d
    have h2 : (V * d) * Real.exp (-(d:ℝ) ^ (2 * P.θ)) ≤ τ5 * (δ / 2) := by
      have e : (V * d) * Real.exp (-(d:ℝ) ^ (2 * P.θ))
          = τ5 * ((d:ℝ) ^ (P.τ + 6) * Real.exp (-1 * (d:ℝ) ^ (2 * P.θ))) := by
        have : (d:ℝ) ^ (-P.τ - 5) * (d:ℝ) ^ (P.τ + 6) = d := by
          rw [← Real.rpow_add x0]
          conv_rhs => rw [← Real.rpow_one (d:ℝ)]
          congr 1; ring
        rw [hτ5, neg_one_mul]
        linear_combination (-(V * Real.exp (-(d:ℝ) ^ (2 * P.θ)))) * this
      rw [e]
      exact mul_le_mul_of_nonneg_left htail τ50.le
    exact le_of_mul_le_mul_left (mk.trans (EX.trans h2)) τ50
  -- conclusion
  have fin : {Y | ¬ ∃ M, GoodFactor P d R Y M ∧
      ∑ e ∈ M \ R, wt s d Y e ≤ (beta s μ + ε) * 2 ^ d ∧
      ∑ e ∈ M \ R, wt s d Y e ^ P.a ≤ C * 2 ^ d} ⊆ Aᶜ ∪ {Y | τ5 ≤ X Y} := by
    intro Y hY
    by_cases yA : Y ∈ A
    swap
    · exact Or.inl yA
    refine Or.inr (show τ5 ≤ X Y from ?_)
    by_contra hX5
    rw [not_le] at hX5
    obtain ⟨N, n1, n2, n3, n4, n5⟩ := yA
    apply hY
    have eN : (N ∪ R) \ R = N := union_sdiff_cancel_right n1
    have d5 : (d:ℝ) ^ (-P.τ - 5) * 2 ≤ (d:ℝ) ^ (-P.τ - 3) := by
      have e : (d:ℝ) ^ (-P.τ - 3) = (d:ℝ) ^ (-P.τ - 5) * (d:ℝ) ^ (2:ℝ) := by
        rw [← Real.rpow_add x0]; congr 1; ring
      rw [e, Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg x0.le _)
    have d4 : (d:ℝ) ^ (-P.τ - 5) * (1 + d) ≤ (d:ℝ) ^ (-P.τ - 3) := by
      have e : (d:ℝ) ^ (-P.τ - 3) = (d:ℝ) ^ (-P.τ - 5) * (d:ℝ) ^ (2:ℝ) := by
        rw [← Real.rpow_add x0]; congr 1; ring
      rw [e, Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg x0.le _)
    refine ⟨N ∪ R, ⟨n2, subset_union_right, ?_, ?_⟩, ?_, ?_⟩
    · refine n4.trans ?_
      rw [← hV]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ d5) V0.le
      linarith [Real.rpow_nonneg x0.le (-P.τ - 5)]
    · set bad1 := N.filter fun e => h < Y e with hbad1
      set F := E.filter fun f => Y ∈ Crow f with hF
      have sub : {e | e ∈ (N ∪ R) \ R ∧ ¬ Eligible P d R Y e}
          ⊆ ↑(bad1 ∪ F.biUnion fun f => parNb f) := by
        rintro e ⟨eM, ne⟩
        rw [eN] at eM
        have eQ : e ∈ (Q d).edgeSet := n2.1 e (mem_union_left _ eM)
        rw [coe_union, Set.mem_union, mem_coe, mem_coe]
        by_cases c : h < Y e
        · exact Or.inl (mem_filter.2 ⟨eM, c⟩)
        refine Or.inr ?_
        have eR : e ∉ R := disjoint_left.1 n1 eM
        have : ¬ ∀ f ∈ parNb e, ({e' | e' ∈ parNb f ∧ Y e' ≤ P.h0 d}.ncard : ℝ)
            ≤ (d : ℝ) ^ (2 * P.θ) := fun a => ne ⟨eQ, eR, not_lt.1 c, a⟩
        push Not at this
        obtain ⟨f, fe, fc⟩ := this
        refine mem_biUnion.2 ⟨f, mem_filter.2 ⟨?_, fc⟩, parNb_symm fe⟩
        exact SimpleGraph.mem_edgeFinset.2 (parNb_edge fe eQ)
      have XF : X Y = #F := by
        rw [hX, hF, ← sum_boole]
        exact sum_congr rfl fun f _ => by
          by_cases c : Y ∈ Crow f <;> simp [c]
      have h1 := Set.ncard_le_ncard sub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at h1
      have h2 : #(bad1 ∪ F.biUnion fun f => parNb f) ≤ #bad1 + #F * d := by
        refine (card_union_le _ _).trans (add_le_add le_rfl ?_)
        exact card_biUnion_le_card_mul _ _ _ fun f _ => card_parNb_le f
      have h3 : (({e | e ∈ (N ∪ R) \ R ∧ ¬ Eligible P d R Y e}.ncard : ℕ) : ℝ)
          ≤ #bad1 + #F * d := by exact_mod_cast h1.trans h2
      refine h3.trans ?_
      have h4 : (#F : ℝ) * d ≤ τ5 * d :=
        mul_le_mul_of_nonneg_right (XF ▸ hX5.le) x0.le
      have h5 := mul_le_mul_of_nonneg_left d4 V0.le
      have e : V * ((d:ℝ) ^ (-P.τ - 5) * (1 + d)) = τ5 + τ5 * d := by rw [hτ5]; ring
      rw [← hV]
      linarith
    · rw [eN]
      exact (sum_le_sum fun e _ => le_max_left _ _).trans n3
    · rw [eN, ← hV]
      exact (expensive_bound N Y n3).1
  have h1 := (measureReal_mono (μ := marks d) fin (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub Am] at h1
  linarith

end Layer
end HyperTours
