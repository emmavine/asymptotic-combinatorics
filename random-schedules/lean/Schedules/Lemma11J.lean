module

public import Schedules.Fourth
public import Schedules.Lemma11I

/-!
# Lemma 11 (c): the conditional fourth moment
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N k : ℕ}

theorem edge_verts (e : Fin N × Fin N) : verts e = {e.1, e.2} := rfl

/-- Configurations of two edges which meet few edges. -/
theorem meet_two (b : Big N) (A : Finset ℕ) (h : List (Perm (Fin N))) (hl : h.length < N / 1000) (gd : Good N h)
    (P : List (Fin N × Fin N)) (P6 : P.length ≤ 6) :
    ∑ α ∈ (al A h).filter (fun α => ¬Disjoint (vl [nrm α.2.1 α.2.2, nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2)]) (vl P)),
      1 / (N : ℝ) ^ (([nrm α.2.1 α.2.2, nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2)].toFinset \ P.toFinset).card) ≤
      4000 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  set el : ℕ × (Fin N × Fin N) → List (Fin N × Fin N) :=
    fun α => [nrm α.2.1 α.2.2, nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2)] with hel
  change ∑ α ∈ (al A h).filter (fun α => ¬Disjoint (vl (el α)) (vl P)),
    1 / (N : ℝ) ^ (((el α).toFinset \ P.toFinset).card) ≤ 4000
  set V := vl P with hV
  have V12 : V.card ≤ 12 := (vl_card_le P).trans (by omega)
  set Q := P.toFinset with hQ
  have Q6 : Q.card ≤ 6 := (List.toFinset_card_le _).trans P6
  have atN : aA A h.length ≤ N / 1000 := by
    refine (aA_bounds A h.length).2.trans ?_
    have : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast (show 1000 * h.length ≤ N by omega)
    linarith
  have atc : ∀ x : ℝ, ∑ _i ∈ At A h, x = aA A h.length * x := fun x => by
    rw [sum_const, nsmul_eq_mul, At_card]
  have esE : ∀ α, (el α).toFinset = es h α := fun α => by
    simp [hel, es, eY]
  have two : ∀ α, ((el α).toFinset \ Q).card ≤ 2 := fun α => by
    rw [esE]; exact (card_le_card sdiff_subset).trans card_le_two
  set S := (al A h).filter (fun α => ¬Disjoint (vl (el α)) V) with hS
  have subS : S ⊆ al A h := filter_subset _ _
  -- the three classes
  set T2 := S.filter (fun α => ((el α).toFinset \ Q).card = 2) with hT2
  set T1 := S.filter (fun α => ((el α).toFinset \ Q).card = 1) with hT1
  set T0 := S.filter (fun α => ((el α).toFinset \ Q).card = 0) with hT0
  have split : ∑ α ∈ S, 1 / (N : ℝ) ^ (((el α).toFinset \ Q).card) ≤
      T2.card * (1 / (N : ℝ) ^ 2) + T1.card * (1 / (N : ℝ)) + T0.card := by
    have pt : ∀ α ∈ S, 1 / (N : ℝ) ^ (((el α).toFinset \ Q).card) =
        (if ((el α).toFinset \ Q).card = 2 then 1 / (N : ℝ) ^ 2 else 0) +
        (if ((el α).toFinset \ Q).card = 1 then 1 / (N : ℝ) else 0) +
        (if ((el α).toFinset \ Q).card = 0 then 1 else 0) := by
      intro α _
      have t := two α
      rcases (show ((el α).toFinset \ Q).card = 0 ∨ ((el α).toFinset \ Q).card = 1 ∨
        ((el α).toFinset \ Q).card = 2 by omega) with q | q | q <;> simp [q]
    rw [sum_congr rfl pt, sum_add_distrib, sum_add_distrib]
    refine le_of_eq ?_
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hT2, hT1, hT0]
  refine split.trans ?_
  -- two new edges
  have n2 : (T2.card : ℝ) ≤ aA A h.length * (48 * N) := by
    have sub : T2 ⊆ (al A h).filter fun α => (vY (rnd h α.1) α.2 ∩ V).Nonempty := by
      intro α hα
      have m := (mem_filter.1 (mem_filter.1 hα).1)
      refine mem_filter.2 ⟨m.1, ?_⟩
      obtain ⟨v, v1, v2⟩ := not_disjoint_iff.1 m.2
      refine ⟨v, mem_inter.2 ⟨?_, v2⟩⟩
      rw [← vY_eq]
      simpa [hel, vl] using v1
    refine (Nat.cast_le.2 (card_le_card sub)).trans ?_
    refine (card_al_filter (fun α => (vY (rnd h α.1) α.2 ∩ V).Nonempty) (fun _ => 48 * (N : ℝ)) fun i hi => ?_).trans
      (le_of_eq (atc _))
    have u := used_of_sched gd.1 (mem_range.1 (mem_filter.1 hi).1)
    set τ := rnd h i with hτ
    have s2 : (univ.filter fun p : Fin N × Fin N => (vY τ p ∩ V).Nonempty) ⊆
        (V ×ˢ univ) ∪ (univ ×ˢ V) ∪ (V.image τ ×ˢ univ) ∪ (univ ×ˢ V.image τ) := by
      intro p hp
      obtain ⟨v, hv⟩ := (mem_filter.1 hp).2
      obtain ⟨v1, v2⟩ := mem_inter.1 hv
      rw [← vY_eq, mem_union, verts_nrm, verts_nrm, mem_insert, mem_singleton, mem_insert, mem_singleton] at v1
      simp only [mem_union, mem_product, mem_univ, and_true, true_and, mem_image]
      rcases v1 with (r | r) | (r | r)
      · exact Or.inl (Or.inl (Or.inl (r ▸ v2)))
      · exact Or.inl (Or.inl (Or.inr (r ▸ v2)))
      · exact Or.inl (Or.inr ⟨v, v2, by rw [r, u.inv]⟩)
      · exact Or.inr ⟨v, v2, by rw [r, u.inv]⟩
    have c1 : (V ×ˢ (univ : Finset (Fin N))).card ≤ 12 * N := by
      rw [card_product, card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ V12
    have c2 : ((univ : Finset (Fin N)) ×ˢ V).card ≤ 12 * N := by
      rw [card_product, card_univ, Fintype.card_fin, mul_comm]; exact Nat.mul_le_mul_right _ V12
    have c3 : (V.image τ ×ˢ (univ : Finset (Fin N))).card ≤ 12 * N := by
      rw [card_product, card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ (card_image_le.trans V12)
    have c4 : ((univ : Finset (Fin N)) ×ˢ V.image τ).card ≤ 12 * N := by
      rw [card_product, card_univ, Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_right _ (card_image_le.trans V12)
    have tot : (univ.filter fun p : Fin N × Fin N => (vY τ p ∩ V).Nonempty).card ≤ 48 * N := by
      have := (card_le_card s2).trans ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
        (add_le_add (card_union_le _ _) le_rfl)) le_rfl))
      omega
    exact_mod_cast tot
  -- one new edge
  have inQ : ∀ i ∈ At A h, ∀ g : Fin N × Fin N, (univ.filter fun p => g ∈ eY (rnd h i) p).card ≤ 4 :=
    fun i hi g => card_has_edge (used_of_sched gd.1 (mem_range.1 (mem_filter.1 hi).1)) g
  have old : ∀ α ∈ S, ((el α).toFinset \ Q).card ≤ 1 → ∃ g ∈ Q, g ∈ es h α := by
    intro α _ q
    by_contra no
    push Not at no
    have d : (es h α) \ Q = es h α := sdiff_eq_self_of_disjoint (disjoint_left.2 fun g g1 g2 => no g g2 g1)
    have c2 : (es h α).card = 2 := by
      have m := (mem_filter.1 (show α ∈ S from ‹_›)).1
      obtain ⟨-, il, -, a1, -⟩ := mem_al m
      have ap := cY_apart (used_of_sched gd.1 il) a1
      have ne : nrm α.2.1 α.2.2 ≠ nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2) := fun w => ap.1 (by rw [w])
      unfold es eY
      exact card_pair ne
    rw [esE, d, c2] at q
    omega
  have n1 : (T1.card : ℝ) ≤ aA A h.length * 24 := by
    have sub : T1 ⊆ (al A h).filter fun α => ∃ g ∈ Q, g ∈ es h α := by
      intro α hα
      obtain ⟨m, q⟩ := mem_filter.1 hα
      exact mem_filter.2 ⟨subS m, old α m q.le⟩
    refine (Nat.cast_le.2 (card_le_card sub)).trans ?_
    refine (card_al_filter (fun α => ∃ g ∈ Q, g ∈ es h α) (fun _ => 24) fun i hi => ?_).trans (le_of_eq (atc _))
    have s2 : (univ.filter fun p : Fin N × Fin N => ∃ g ∈ Q, g ∈ es h (i, p)) ⊆
        Q.biUnion fun g => univ.filter fun p => g ∈ eY (rnd h i) p := by
      intro p hp
      obtain ⟨g, g1, g2⟩ := (mem_filter.1 hp).2
      exact mem_biUnion.2 ⟨g, g1, mem_filter.2 ⟨mem_univ _, g2⟩⟩
    have tot : (univ.filter fun p : Fin N × Fin N => ∃ g ∈ Q, g ∈ es h (i, p)).card ≤ 24 :=
      (card_le_card s2).trans ((card_biUnion_le_card_mul _ _ 4 fun g _ => inQ i hi g).trans (by omega))
    exact_mod_cast tot
  -- no new edge
  have n0 : (T0.card : ℝ) ≤ 3456 := by
    set I : Fin N × Fin N → Finset ℕ := fun g => V.biUnion fun z => (At A h).filter fun i => rnd h i g.1 = z with hI
    have I12 : ∀ g, (I g).card ≤ 12 := fun g =>
      (card_biUnion_le_card_mul _ _ 1 fun z _ => card_rounds gd.1 g.1 z).trans (by omega)
    set W := Q.biUnion fun g => (I g).biUnion fun i =>
      (univ.filter fun p => g ∈ eY (rnd h i) p).image fun p => (i, p) with hW
    have sub : T0 ⊆ W := by
      intro α hα
      obtain ⟨m, q⟩ := mem_filter.1 hα
      obtain ⟨g, gQ, gs⟩ := old α m (by omega)
      have mA := subS m
      obtain ⟨iA, il, -, a1, -⟩ := mem_al mA
      have u := used_of_sched gd.1 il
      have allQ : es h α ⊆ Q := by
        have e : (es h α) \ Q = ∅ := by rw [← esE]; exact card_eq_zero.1 q
        exact sdiff_eq_empty_iff_subset.1 e
      have inV : ∀ f ∈ es h α, verts f ⊆ V := fun f hf => mem_vl (List.mem_toFinset.1 (allQ hf))
      -- the round sends `g.1` into `V`
      have img : rnd h α.1 g.1 ∈ V := by
        have g1v : g.1 ∈ verts g := by rw [edge_verts]; exact mem_insert_self _ _
        have m1 : nrm α.2.1 α.2.2 ∈ es h α := mem_insert_self _ _
        have m2 : nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2) ∈ es h α := mem_insert_of_mem (mem_singleton_self _)
        simp only [es, eY, mem_insert, mem_singleton] at gs
        rcases gs with r | r
        · have g1m : g.1 = α.2.1 ∨ g.1 = α.2.2 := by
            have t := g1v
            rw [r] at t ⊢
            rwa [verts_nrm, mem_insert, mem_singleton] at t
          refine inV _ m2 ?_
          rw [verts_nrm, mem_insert, mem_singleton]
          rcases g1m with e | e <;> rw [e]
          exacts [Or.inl rfl, Or.inr rfl]
        · have g1m : g.1 = rnd h α.1 α.2.1 ∨ g.1 = rnd h α.1 α.2.2 := by
            have t := g1v
            rw [r] at t ⊢
            rwa [verts_nrm, mem_insert, mem_singleton] at t
          refine inV _ m1 ?_
          rw [verts_nrm, mem_insert, mem_singleton]
          rcases g1m with e | e <;> rw [e, u.inv]
          exacts [Or.inl rfl, Or.inr rfl]
      refine mem_biUnion.2 ⟨g, gQ, mem_biUnion.2 ⟨α.1, ?_, mem_image.2 ⟨α.2, mem_filter.2 ⟨mem_univ _, gs⟩, rfl⟩⟩⟩
      exact mem_biUnion.2 ⟨_, img, mem_filter.2 ⟨iA, rfl⟩⟩
    have Wc : W.card ≤ 3456 := by
      have each : ∀ g ∈ Q, ((I g).biUnion fun i =>
          (univ.filter fun p => g ∈ eY (rnd h i) p).image fun p => (i, p)).card ≤ 12 * 4 := by
        intro g _
        refine (card_biUnion_le_card_mul _ _ 4 fun i hi => ?_).trans (Nat.mul_le_mul_right _ (I12 g))
        obtain ⟨z, _, q⟩ := mem_biUnion.1 hi
        exact card_image_le.trans (inQ i (mem_filter.1 q).1 g)
      exact (card_biUnion_le_card_mul _ _ _ each).trans (by omega)
    exact_mod_cast (card_le_card sub).trans Wc
  have a0 := (aA_bounds A h.length).1
  have e2 : (T2.card : ℝ) * (1 / (N : ℝ) ^ 2) ≤ 1 := by
    rw [mul_one_div, div_le_one (pow_pos hN0 2)]
    have m := mul_le_mul_of_nonneg_right atN (show (0 : ℝ) ≤ 48 * N by positivity)
    have z : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have e1 : (T1.card : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hN0]
    linarith
  linarith

/-- Single edges which meet few edges. -/
theorem meet_one (b : Big N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (P : List (Fin N × Fin N))
    (P6 : P.length ≤ 6) :
    ∑ e ∈ (edges G).filter (fun e => ¬Disjoint (vl [e]) (vl P)),
      1 / (N : ℝ) ^ (([e].toFinset \ P.toFinset).card) ≤ 4000 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  set V := vl P with hV
  have V12 : V.card ≤ 12 := (vl_card_le P).trans (by omega)
  set Q := P.toFinset with hQ
  have Q6 : Q.card ≤ 6 := (List.toFinset_card_le _).trans P6
  set S := (edges G).filter (fun e => ¬Disjoint (vl [e]) V) with hS
  have pt : ∀ e ∈ S, 1 / (N : ℝ) ^ (([e].toFinset \ Q).card) ≤ (if e ∈ Q then 1 else 0) + 1 / (N : ℝ) := by
    intro e _
    have l : [e].toFinset = {e} := rfl
    rw [l]
    split_ifs with q
    · rw [sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 q), card_empty, pow_zero, div_one]
      have : (0 : ℝ) ≤ 1 / N := by positivity
      linarith
    · rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 q), card_singleton, pow_one, zero_add]
  have cS : (S.card : ℝ) ≤ 24 * N := by
    have sub : S ⊆ (V ×ˢ univ) ∪ (univ ×ˢ V) := by
      intro e he
      obtain ⟨v, v1, v2⟩ := not_disjoint_iff.1 (mem_filter.1 he).2
      have l : vl [e] = verts e := by simp [vl]
      rw [l, edge_verts, mem_insert, mem_singleton] at v1
      rw [mem_union, mem_product, mem_product]
      rcases v1 with r | r
      · exact Or.inl ⟨r ▸ v2, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, r ▸ v2⟩
    have tot : S.card ≤ 24 * N := by
      refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
      rw [card_product, card_product, card_univ, Fintype.card_fin]
      have := Nat.mul_le_mul_right N V12
      rw [mul_comm N]
      omega
    exact_mod_cast tot
  refine (sum_le_sum pt).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have c1 : ((S.filter fun e => e ∈ Q).card : ℝ) ≤ 6 := by
    have : (S.filter fun e => e ∈ Q).card ≤ 6 := (card_le_card fun e he => (mem_filter.1 he).2).trans Q6
    exact_mod_cast this
  have c2 : (S.card : ℝ) * (1 / (N : ℝ)) ≤ 24 := by
    rw [mul_one_div, div_le_iff₀ hN0]; exact cS
  linarith

/-- `(x + y)^4 ≤ 8 (x^4 + y^4)`. -/
theorem pow4_add_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have a : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have b : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have c := pow_le_pow_left₀ (sq_nonneg _) a 2
  nlinarith

/-- A centred variable has fourth moment at most sixteen times the raw one. -/
theorem ex_centred_fourth {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (ne : (pm G univ).Nonempty)
    (f : Perm (Fin N) → ℝ) : ex G (fun σ => (f σ - ex G f) ^ 4) ≤ 16 * ex G (fun σ => f σ ^ 4) := by
  have c : (0 : ℝ) < (pm G univ).card := by exact_mod_cast ne.card_pos
  have m0 : ∀ g : Perm (Fin N) → ℝ, (∀ σ, 0 ≤ g σ) → 0 ≤ ex G g := fun g g0 =>
    div_nonneg (sum_nonneg fun σ _ => g0 σ) c.le
  have jensen : ∀ g : Perm (Fin N) → ℝ, (ex G g) ^ 2 ≤ ex G (fun σ => g σ ^ 2) := by
    intro g
    have v := ex_var_le ne g 0
    simp only [sub_zero] at v
    have e : ex G (fun σ => (g σ - ex G g) ^ 2) = ex G (fun σ => g σ ^ 2) - (ex G g) ^ 2 := by
      have r : (fun σ => (g σ - ex G g) ^ 2) = fun σ => g σ ^ 2 + (-(2 * ex G g) * g σ + (ex G g) ^ 2) := by
        funext σ; ring
      rw [r, ex_add, ex_add, ex_const_mul, ex_const ne]; ring
    have := m0 (fun σ => (g σ - ex G g) ^ 2) (fun σ => sq_nonneg _)
    linarith
  have j4 : (ex G f) ^ 4 ≤ ex G (fun σ => f σ ^ 4) := by
    have a := jensen f
    have b := jensen (fun σ => f σ ^ 2)
    have e : (fun σ => (f σ ^ 2) ^ 2) = fun σ => f σ ^ 4 := by funext σ; ring
    rw [e] at b
    have c' := pow_le_pow_left₀ (sq_nonneg _) a 2
    have : (ex G f) ^ 4 = ((ex G f) ^ 2) ^ 2 := by ring
    linarith
  have le : ex G (fun σ => (f σ - ex G f) ^ 4) ≤ ex G (fun σ => 8 * f σ ^ 4 + 8 * (ex G f) ^ 4) := by
    refine ex_mono fun σ _ => ?_
    have := pow4_add_le (f σ) (-(ex G f))
    rw [← sub_eq_add_neg] at this
    have e : (-(ex G f)) ^ 4 = (ex G f) ^ 4 := by ring
    linarith
  rw [ex_add, ex_const_mul, ex_const ne] at le
  linarith

noncomputable def wt (A : Finset ℕ) (h : List (Perm (Fin N))) (e : Fin N × Fin N) : ℝ :=
  (∑ i ∈ At A h, cY (hostGraph h) (rnd h i) e.1 e.2) + ∑ i ∈ At A h, cY (hostGraph h) (rnd h i) e.2 e.1

set_option maxHeartbeats 1600000 in
/-- **Lemma 11 (c)**, on the good histories. -/
theorem fourth_good (b : Big N) (A : Finset ℕ) (h : List (Perm (Fin N))) (hl : h.length < N / 1000)
    (gd : Good N h) :
    ex (hostGraph h) (fun σ => (YA A h σ - Bst A h) ^ 4) ≤ 10000000000000000000000000 * ((N : ℝ) ^ 2 * Rn N) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  set R := Rn N with hR
  have s := sizes_of b hl.le
  have host := isHost_of_sched gd.1
  have reg := gd.2
  rw [← hR] at reg
  have ne : (pm (hostGraph h) univ).Nonempty := nextSet_nonempty gd.1 s b.even
  have htN : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast (show 1000 * h.length ≤ N by omega)
  have k0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - h.length with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have al1 : aA A h.length ≤ N / 1000 := (aA_bounds A _).2.trans (by linarith)
  -- the quadratic part
  have Qb : ex (hostGraph h) (fun σ => QA A h σ ^ 4) ≤ 10000000000000000000000 * ((N : ℝ) ^ 2 * R) := by
    have r := ex_fourth_le host s b.even reg R1 RN (al A h)
      (fun α => [nrm α.2.1 α.2.2, nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2)]) 2 (by norm_num) le_rfl
      (fun α hα => ?_) ?_ (fun P P6 => meet_two b A h hl gd P P6) (fun _ => 1) (fun _ _ => zero_le_one)
      (fun _ _ => le_rfl)
    · rw [← hj] at r
      refine le_trans (le_of_eq (ex_congr fun σ _ => ?_)) r
      congr 1
      unfold QA
      rw [← hj]
      refine sum_congr rfl fun α hα => ?_
      obtain ⟨-, il, -, a1, -⟩ := mem_al hα
      unfold mm
      simp
    · obtain ⟨-, il, -, a1, a2⟩ := mem_al hα
      have ap := cY_apart (used_of_sched gd.1 il) a1
      refine ⟨rfl, ?_, ?_⟩
      · exact List.pairwise_pair.2 ap
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> [exact nrm_mem a1; exact nrm_mem a2]
    · rw [div_le_iff₀ (pow_pos hN0 2)]
      have c := (card_al_le A h).trans (mul_le_mul_of_nonneg_right al1 (sq_nonneg (N : ℝ)))
      have z : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
      refine c.trans ?_
      have e : (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 := by ring
      have e2 : (N : ℝ) / 1000 * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 / 1000 := by ring
      linarith
  -- the linear part
  set M : Perm (Fin N) → ℝ := fun σ => ∑ e ∈ edges (hostGraph h), wt A h e * me j e σ with hM
  have wt0 : ∀ e, 0 ≤ wt A h e := by
    intro e
    have c0 : ∀ i x y, 0 ≤ cY (hostGraph h) (rnd h i) x y := fun i x y => by
      unfold cY; exact mul_nonneg (gi_nonneg _ _) (gi_nonneg _ _)
    exact add_nonneg (sum_nonneg fun i _ => c0 _ _ _) (sum_nonneg fun i _ => c0 _ _ _)
  have wt1 : ∀ e, wt A h e ≤ (N : ℝ) / 500 := by
    intro e
    have c1 : ∀ i x y, cY (hostGraph h) (rnd h i) x y ≤ 1 := fun i x y => by
      unfold cY gi; split_ifs <;> norm_num
    have one : ∀ x y : Fin N, ∑ i ∈ At A h, cY (hostGraph h) (rnd h i) x y ≤ aA A h.length := by
      intro x y
      refine (sum_le_card_nsmul _ _ 1 fun i _ => c1 i x y).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, mul_one, At_card]
    have a := add_le_add (one e.1 e.2) (one e.2 e.1)
    unfold wt
    linarith
  have Mb : ex (hostGraph h) (fun σ => M σ ^ 4) ≤ 200000000000 * ((N : ℝ) ^ 6 * R) := by
    set c : ℝ := (N : ℝ) / 500 with hc
    have c0 : 0 < c := div_pos hN0 (by norm_num)
    have r := ex_fourth_le host s b.even reg R1 RN (edges (hostGraph h)) (fun e => [e]) 1 one_pos (by norm_num)
      (fun e he => ⟨rfl, List.pairwise_singleton _ _, fun f hf => by rw [List.mem_singleton] at hf; rwa [hf]⟩) ?_
      (fun P P6 => meet_one b (hostGraph h) P P6) (fun e => wt A h e / c)
      (fun e _ => div_nonneg (wt0 e) c0.le) (fun e _ => (div_le_one c0).2 (wt1 e))
    swap
    · rw [pow_one, div_le_iff₀ hN0]
      have q : (edges (hostGraph h)).card ≤ N * N :=
        (card_le_univ _).trans (by simp)
      have : ((edges (hostGraph h)).card : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast q
      exact this
    rw [← hj] at r
    have e : ex (hostGraph h) (fun σ => M σ ^ 4) = c ^ 4 * ex (hostGraph h) (fun σ =>
        (∑ e ∈ edges (hostGraph h), wt A h e / c * (([e].map fun f => me j f σ).prod)) ^ 4) := by
      rw [← ex_const_mul]
      refine ex_congr fun σ _ => ?_
      rw [← mul_pow, mul_sum]
      congr 1
      refine sum_congr rfl fun e _ => ?_
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, mul_div_cancel₀ _ c0.ne']
    rw [e]
    refine (mul_le_mul_of_nonneg_left r (pow_nonneg c0.le _)).trans ?_
    have e2 : c ^ 4 * (10000000000000000000000 * ((N : ℝ) ^ 2 * R)) =
        160000000000 * ((N : ℝ) ^ 6 * R) := by rw [hc]; ring
    rw [e2]
    have : 0 ≤ (N : ℝ) ^ 6 * R := by
      have : 0 ≤ R := by linarith
      positivity
    linarith
  -- `L` differs from `M` by a constant
  have LM : ∀ σ ∈ pm (hostGraph h) univ, LA A h σ = M σ + ∑ e ∈ edges (hostGraph h), wt A h e / j := by
    intro σ hσ
    have a := sum_eq_edges hσ (fun x y => ∑ i ∈ At A h, cY (hostGraph h) (rnd h i) x y)
    have a' : LA A h σ = ∑ e ∈ edges (hostGraph h), wt A h e * (if σ e.1 = e.2 then 1 else 0) := a
    rw [a', hM, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    unfold me
    ring
  have LC : ∀ σ ∈ pm (hostGraph h) univ, LA A h σ - ex (hostGraph h) (LA A h) = M σ - ex (hostGraph h) M := by
    intro σ hσ
    rw [LM σ hσ, ex_congr LM, ex_add, ex_const ne]; ring
  -- assembly
  set l : Perm (Fin N) → ℝ := fun σ => 2 / j * (M σ - ex (hostGraph h) M) with hl'
  set q : Perm (Fin N) → ℝ := fun σ => QA A h σ - ex (hostGraph h) (QA A h) with hq
  have split : ∀ σ ∈ pm (hostGraph h) univ, YA A h σ - Bst A h = l σ + q σ := by
    intro σ hσ
    have d := fun σ hσ => YA_decomp (A := A) gd.1 j j0.ne' hj (σ := σ) hσ
    have B' : Bst A h = 2 / j * ex (hostGraph h) (LA A h) -
        (∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2 + ex (hostGraph h) (QA A h) := by
      rw [Bst_eq, ex_congr d, ex_add]
      have : ex (hostGraph h) (fun σ => 2 / j * LA A h σ -
          (∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2) =
          2 / j * ex (hostGraph h) (LA A h) -
            (∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2 := by
        have e : (fun σ => 2 / j * LA A h σ -
            (∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2) = fun σ => 2 / j * LA A h σ +
            -((∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2) := by
          funext σ; ring
        rw [e, ex_add, ex_const_mul, ex_const ne, ← sub_eq_add_neg]
      rw [this]
    simp only [hl', hq]
    rw [d σ hσ, B', ← LC σ hσ]; ring
  have pt : ex (hostGraph h) (fun σ => (YA A h σ - Bst A h) ^ 4) ≤
      ex (hostGraph h) (fun σ => 8 * l σ ^ 4 + 8 * q σ ^ 4) := by
    refine ex_mono fun σ hσ => ?_
    rw [split σ hσ]
    have := pow4_add_le (l σ) (q σ)
    linarith
  rw [ex_add, ex_const_mul, ex_const_mul] at pt
  refine pt.trans ?_
  have R0 : 0 ≤ R := by linarith
  have lb : ex (hostGraph h) (fun σ => l σ ^ 4) ≤ 100000000000000 * ((N : ℝ) ^ 2 * R) := by
    have e : ex (hostGraph h) (fun σ => l σ ^ 4) =
        (2 / j) ^ 4 * ex (hostGraph h) (fun σ => (M σ - ex (hostGraph h) M) ^ 4) := by
      rw [← ex_const_mul]; exact ex_congr fun σ _ => by simp only [hl']; ring
    rw [e]
    have v := (ex_centred_fourth ne M).trans (mul_le_mul_of_nonneg_left Mb (by norm_num : (0 : ℝ) ≤ 16))
    have c : (2 / j) ^ 4 ≤ 17 / (N : ℝ) ^ 4 := by
      rw [div_pow, div_le_div_iff₀ (pow_pos j0 4) (pow_pos hN0 4)]
      have p := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 4
      have z : (0 : ℝ) ≤ (N : ℝ) ^ 4 := by positivity
      rw [mul_pow] at p
      norm_num at p ⊢
      linarith
    have w0 : 0 ≤ ex (hostGraph h) (fun σ => (M σ - ex (hostGraph h) M) ^ 4) := by
      unfold ex
      exact div_nonneg (sum_nonneg fun σ _ => by positivity) (Nat.cast_nonneg _)
    refine (mul_le_mul c v w0 (by positivity)).trans ?_
    have e2 : 17 / (N : ℝ) ^ 4 * (16 * (200000000000 * ((N : ℝ) ^ 6 * R))) =
        54400000000000 * ((N : ℝ) ^ 2 * R) := by field_simp; ring
    rw [e2]
    have : 0 ≤ (N : ℝ) ^ 2 * R := mul_nonneg (sq_nonneg _) R0
    linarith
  have qb : ex (hostGraph h) (fun σ => q σ ^ 4) ≤ 16 * (10000000000000000000000 * ((N : ℝ) ^ 2 * R)) :=
    (ex_centred_fourth ne (QA A h)).trans (mul_le_mul_of_nonneg_left Qb (by norm_num))
  have : 0 ≤ (N : ℝ) ^ 2 * R := mul_nonneg (sq_nonneg _) R0
  linarith

/-- **Lemma 11 (c).** -/
theorem E_fourth_le (b : Big N) (A : Finset ℕ) {k : ℕ} (hk : k < N / 1000) :
    (qKern N).E k (fun h => ex (hostGraph h) (fun σ => (YA A h σ - Bst A h) ^ 4)) [] ≤
      20000000000000000000000000 * ((N : ℝ) ^ 2 * Rn N) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  have s := sizes_of b hk.le
  have kN : 1000 * (k : ℝ) ≤ N := by exact_mod_cast (show 1000 * k ≤ N by omega)
  set f : List (Perm (Fin N)) → ℝ := fun h => ex (hostGraph h) (fun σ => (YA A h σ - Bst A h) ^ 4) with hf
  set c : ℝ := 10000000000000000000000000 * ((N : ℝ) ^ 2 * R) with hc
  have c0 : 0 ≤ c := mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) R0)
  have good : ∀ h : List (Perm (Fin N)), h.length = k → Good N h → f h ≤ c := by
    intro h hl gd
    exact fourth_good b A h (hl ▸ hk) gd
  set K : ℝ := (N : ℝ) ^ 8 with hK
  have bad : ∀ h : List (Perm (Fin N)), h.length = k → Sched h → f h ≤ K := by
    intro h hl hh
    have al1 : aA A h.length ≤ N / 1000 := (aA_bounds A _).2.trans (by rw [hl]; linarith)
    have bd : ∀ σ : Perm (Fin N), |YA A h σ - Bst A h| ≤ (N : ℝ) ^ 2 / 1000 := by
      intro σ
      have y := YA_bounds A h σ
      have z := Bst_bounds A h
      have : aA A h.length * N ≤ (N : ℝ) ^ 2 / 1000 :=
        (mul_le_mul_of_nonneg_right al1 hN0.le).trans (le_of_eq (by ring))
      rw [abs_le]; constructor <;> linarith [y.1, y.2, z.1, z.2]
    have each : ∀ σ : Perm (Fin N), (YA A h σ - Bst A h) ^ 4 ≤ K := by
      intro σ
      have p := pow_le_pow_left₀ (abs_nonneg _) (bd σ) 4
      rw [pow_abs, abs_of_nonneg (by positivity)] at p
      refine p.trans ?_
      have e : ((N : ℝ) ^ 2 / 1000) ^ 4 = (N : ℝ) ^ 8 / 1000000000000 := by ring
      have z : (0 : ℝ) ≤ (N : ℝ) ^ 8 := by positivity
      rw [e, hK]; linarith
    simp only [hf]
    unfold ex
    rcases (pm (hostGraph h) univ).eq_empty_or_nonempty with e | ne
    · rw [e, sum_empty, zero_div]; positivity
    have cp : (0 : ℝ) < (pm (hostGraph h) univ).card := by exact_mod_cast ne.card_pos
    rw [div_le_iff₀ cp]
    refine (sum_le_card_nsmul _ _ K fun σ _ => each σ).trans (le_of_eq (by rw [nsmul_eq_mul, mul_comm]))
  have main := E_good_le b hk.le f (fun _ => c) K (by positivity) (fun _ => c0) good bad
  refine main.trans ?_
  have tiny : K * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 20)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) b.tiny
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [(qKern N).E_const]
  have : (1 : ℝ) ≤ (N : ℝ) ^ 2 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) R1
  rw [hc]
  linarith

end Schedules
