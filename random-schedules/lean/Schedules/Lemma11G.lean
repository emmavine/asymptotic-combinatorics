module

public import Schedules.Lemma11F

/-!
# Lemma 11 (b): the second moment of the quadratic part
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N k : ℕ}

set_option maxHeartbeats 1600000 in
/-- The non diagonal part of `E Q^A Q^A'`, one configuration fixed. -/
theorem rest_row (b : Big N) (A A' : Finset ℕ) (h : List (Perm (Fin N))) (hl : h.length < N / 1000) (gd : Good N h)
    {α : ℕ × (Fin N × Fin N)} (hα : α ∈ al A h) :
    ∑ α' ∈ (al A' h).filter (fun α' => ¬(α'.1 = α.1 ∧ es h α' = es h α)),
        |ex (hostGraph h) (fun σ => mm ((N : ℝ) - 1 - h.length) h α σ * mm ((N : ℝ) - 1 - h.length) h α' σ)| ≤
      (al A' h).card * (10 ^ 19 * (Rn N + 1) / (N : ℝ) ^ 6) + 16 * N * aA A' h.length * (10 ^ 16 / (N : ℝ) ^ 5) +
      33 * N * (10 ^ 13 / (N : ℝ) ^ 4) + 8 * aA A' h.length * (10 ^ 16 / (N : ℝ) ^ 4) +
      128 * (10 ^ 13 / (N : ℝ) ^ 3) +
      10 ^ 13 / (N : ℝ) ^ 2 * ((al A' h).filter fun α' => α'.1 ≠ α.1 ∧ es h α = es h α').card := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  have s := sizes_of b hl.le
  have host := isHost_of_sched gd.1
  have reg := gd.2
  rw [← hR] at reg
  obtain ⟨iA, il, -, a1, a2⟩ := mem_al hα
  have u := used_of_sched gd.1 il
  have al' : aA A' h.length ≤ N / 1000 := by
    refine (aA_bounds A' h.length).2.trans ?_
    have : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast (show 1000 * h.length ≤ N by omega)
    linarith
  set V := vs h α with hV
  have V4 : V.card ≤ 4 := card_vY _ _
  set c1 : ℝ := 10 ^ 16 / (N : ℝ) ^ 5 with hc1
  set c2 : ℝ := 10 ^ 13 / (N : ℝ) ^ 4 with hc2
  set cc : ℝ := 10 ^ 16 / (N : ℝ) ^ 4 with hcc
  set c3 : ℝ := 10 ^ 13 / (N : ℝ) ^ 3 with hc3
  set c4 : ℝ := 10 ^ 13 / (N : ℝ) ^ 2 with hc4
  set base : ℝ := 10 ^ 19 * (R + 1) / (N : ℝ) ^ 6 with hbase
  have base0 : 0 ≤ base := div_nonneg (by positivity) (by positivity)
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  have cc0 : 0 ≤ cc := by positivity
  have c30 : 0 ≤ c3 := by positivity
  have c40 : 0 ≤ c4 := by positivity
  set F : ℕ × (Fin N × Fin N) → ℝ := fun α' => base +
    (if 1 ≤ (V ∩ vs h α').card then c1 else 0) + (if 2 ≤ (V ∩ vs h α').card then c2 else 0) +
    (if (es h α ∩ es h α').Nonempty then cc else 0) +
    (if (es h α ∩ es h α').Nonempty ∧ Meet (es h α) (es h α') then c3 else 0) +
    (if α'.1 ≠ α.1 ∧ es h α = es h α' then c4 else 0) with hF
  have pos : ∀ (P : Prop) [Decidable P] (x : ℝ), 0 ≤ x → 0 ≤ (if P then x else 0) := fun P _ x hx => by
    split_ifs <;> [exact hx; exact le_rfl]
  have F0 : ∀ α', 0 ≤ F α' := fun α' => by
    simp only [hF]
    linarith [pos (1 ≤ (V ∩ vs h α').card) c1 c10, pos (2 ≤ (V ∩ vs h α').card) c2 c20,
      pos ((es h α ∩ es h α').Nonempty) cc cc0, pos ((es h α ∩ es h α').Nonempty ∧ Meet (es h α) (es h α')) c3 c30,
      pos (α'.1 ≠ α.1 ∧ es h α = es h α') c4 c40]
  have each : ∀ α' ∈ (al A' h).filter (fun α' => ¬(α'.1 = α.1 ∧ es h α' = es h α)),
      |ex (hostGraph h) (fun σ => mm ((N : ℝ) - 1 - h.length) h α σ * mm ((N : ℝ) - 1 - h.length) h α' σ)| ≤ F α' := by
    intro α' hα'
    obtain ⟨m, nd⟩ := mem_filter.1 hα'
    obtain ⟨-, il', -, b1, b2⟩ := mem_al m
    have r := abs_ex_pairpair_le host s b.even reg R0 RN u (used_of_sched gd.1 il') a1 a2 b1 b2
    refine r.trans ?_
    have e : (eY (rnd h α.1) α.2 = eY (rnd h α'.1) α'.2) ↔ α'.1 ≠ α.1 ∧ es h α = es h α' :=
      ⟨fun q => ⟨fun w => nd ⟨w, q.symm⟩, q⟩, fun q => q.2⟩
    rw [if_congr e rfl rfl]
    exact le_of_eq rfl
  refine (sum_le_sum each).trans ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun α' _ _ => F0 α') ?_
  have ite_sum : ∀ (P : ℕ × (Fin N × Fin N) → Prop) [DecidablePred P] (x : ℝ),
      ∑ α' ∈ al A' h, (if P α' then x else 0) = ((al A' h).filter P).card * x := by
    intro P _ x
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp only [hF, sum_add_distrib]
  rw [sum_const, nsmul_eq_mul, ite_sum, ite_sum, ite_sum, ite_sum, ite_sum]
  have atc : ∀ x : ℝ, ∑ _i ∈ At A' h, x = aA A' h.length * x := fun x => by
    rw [sum_const, nsmul_eq_mul, At_card]
  have n1 : (((al A' h).filter fun α' => 1 ≤ (V ∩ vs h α').card).card : ℝ) ≤ 16 * N * aA A' h.length := by
    refine (card_al_filter (fun α' => 1 ≤ (V ∩ vs h α').card) (fun _ => 16 * (N : ℝ)) fun i _ => ?_).trans (le_of_eq (by rw [atc]; ring))
    have r := card_share1 (rnd h i) V4
    have e : (univ.filter fun p : Fin N × Fin N => 1 ≤ (V ∩ vs h (i, p)).card) =
        univ.filter fun p => 1 ≤ (vY (rnd h i) p ∩ V).card :=
      filter_congr fun p _ => by rw [inter_comm]; rfl
    rw [e]
    exact_mod_cast r
  have n2 : (((al A' h).filter fun α' => 2 ≤ (V ∩ vs h α').card).card : ℝ) ≤ 33 * N := by
    set f : ℕ → ℕ := fun i => (V.filter fun x => rnd h i x ∈ V).card with hf
    have per : ∀ i ∈ At A' h, ((univ.filter fun p : Fin N × Fin N => 2 ≤ (V ∩ vs h (i, p)).card).card : ℝ) ≤
        64 + 2 * N * f i := by
      intro i hi
      have il' : i < h.length := mem_range.1 (mem_filter.1 hi).1
      have u' := used_of_sched gd.1 il'
      have e : (univ.filter fun p : Fin N × Fin N => 2 ≤ (V ∩ vs h (i, p)).card) =
          univ.filter fun p => 2 ≤ (vY (rnd h i) p ∩ V).card :=
        filter_congr fun p _ => by rw [inter_comm]; rfl
      rw [e]
      have sub := card_share2 u' (S := V)
      have SS : (V ×ˢ V).card ≤ 16 := by rw [card_product]; exact Nat.mul_le_mul V4 V4
      have S1 : (V ×ˢ V.image (rnd h i)).card ≤ 16 := by
        rw [card_product]; exact Nat.mul_le_mul V4 (card_image_le.trans V4)
      have S2 : (V.image (rnd h i) ×ˢ V).card ≤ 16 := by
        rw [card_product]; exact Nat.mul_le_mul (card_image_le.trans V4) V4
      have S3 : (V.image (rnd h i) ×ˢ V.image (rnd h i)).card ≤ 16 := by
        rw [card_product]; exact Nat.mul_le_mul (card_image_le.trans V4) (card_image_le.trans V4)
      have F1 : ((V.filter fun x => rnd h i x ∈ V) ×ˢ (univ : Finset (Fin N))).card = f i * N := by
        rw [card_product, card_univ, Fintype.card_fin]
      have F2 : ((univ : Finset (Fin N)) ×ˢ (V.filter fun x => rnd h i x ∈ V)).card = N * f i := by
        rw [card_product, card_univ, Fintype.card_fin]
      have := (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
        (add_le_add ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add
          (card_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl))
      rw [F1, F2] at this
      have tot : (univ.filter fun p : Fin N × Fin N => 2 ≤ (vY (rnd h i) p ∩ V).card).card ≤ 64 + 2 * N * f i := by
        have : 2 * N * f i = f i * N + N * f i := by ring
        omega
      exact_mod_cast tot
    refine (card_al_filter (fun α' => 2 ≤ (V ∩ vs h α').card) (fun i => 64 + 2 * (N : ℝ) * f i) per).trans ?_
    rw [sum_add_distrib, atc, ← mul_sum]
    have r := sum_rounds gd.1 (A := A') V4
    have r' : ∑ i ∈ At A' h, (f i : ℝ) ≤ 16 := by exact_mod_cast r
    have := mul_le_mul_of_nonneg_left r' (show (0 : ℝ) ≤ 2 * N by positivity)
    linarith
  have com8 : ∀ i : ℕ, (univ.filter fun p : Fin N × Fin N => (es h α ∩ es h (i, p)).Nonempty) ⊆
      (es h α).biUnion fun g => univ.filter fun p => g ∈ eY (rnd h i) p := by
    intro i p hp
    obtain ⟨g, hg⟩ := (mem_filter.1 hp).2
    obtain ⟨g1, g2⟩ := mem_inter.1 hg
    exact mem_biUnion.2 ⟨g, g1, mem_filter.2 ⟨mem_univ _, g2⟩⟩
  have per3 : ∀ i ∈ At A' h, (univ.filter fun p : Fin N × Fin N => (es h α ∩ es h (i, p)).Nonempty).card ≤ 8 := by
    intro i hi
    have il' : i < h.length := mem_range.1 (mem_filter.1 hi).1
    have u' := used_of_sched gd.1 il'
    have two : (es h α).card ≤ 2 := card_le_two
    refine (card_le_card (com8 i)).trans ((card_biUnion_le_card_mul _ _ 4 fun g _ => card_has_edge u' g).trans ?_)
    omega
  have n3 : (((al A' h).filter fun α' => (es h α ∩ es h α').Nonempty).card : ℝ) ≤ 8 * aA A' h.length := by
    refine (card_al_filter (fun α' => (es h α ∩ es h α').Nonempty) (fun _ => 8) fun i hi => ?_).trans (le_of_eq (by rw [atc]; ring))
    exact_mod_cast per3 i hi
  have n4 : (((al A' h).filter fun α' => (es h α ∩ es h α').Nonempty ∧ Meet (es h α) (es h α')).card : ℝ) ≤
      128 := by
    set I' := (V ×ˢ V).biUnion fun q => (At A' h).filter fun i => rnd h i q.1 = q.2 with hI'
    have I16 : I'.card ≤ 16 := by
      have SS : (V ×ˢ V).card ≤ 16 := by rw [card_product]; exact Nat.mul_le_mul V4 V4
      refine (card_biUnion_le_card_mul _ _ 1 fun q _ => card_rounds gd.1 q.1 q.2).trans ?_
      omega
    have mem : ∀ i ∈ At A' h, ∀ p : Fin N × Fin N,
        (es h α ∩ es h (i, p)).Nonempty ∧ Meet (es h α) (es h (i, p)) → i ∈ I' := by
      intro i hi p ⟨⟨g, hg⟩, g1, hg1, g2, hg2, ap⟩
      have il' : i < h.length := mem_range.1 (mem_filter.1 hi).1
      have u' := used_of_sched gd.1 il'
      set τ' := rnd h i with hτ
      obtain ⟨gα, gα'⟩ := mem_inter.1 hg
      obtain ⟨g1α, g1n⟩ := mem_sdiff.1 hg1
      obtain ⟨g2α', g2n⟩ := mem_sdiff.1 hg2
      have vsub : ∀ e ∈ es h α, verts e ⊆ V := by
        intro e he
        have : V = verts (nrm α.2.1 α.2.2) ∪ verts (nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2)) := (vY_eq _ _).symm
        rw [this]
        simp only [es, eY, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> [exact subset_union_left; exact subset_union_right]
      -- `τ'` sends the vertices of one edge of the second pair onto the other
      have swap : ∀ e e' : Fin N × Fin N, e ∈ es h (i, p) → e' ∈ es h (i, p) → e ≠ e' → ∀ z ∈ verts e',
          ∃ w ∈ verts e, τ' w = z := by
        intro e e' he he' ne z hz
        have key : ∀ w ∈ verts (nrm p.1 p.2), τ' w ∈ verts (nrm (τ' p.1) (τ' p.2)) := by
          intro w hw
          rw [verts_nrm, mem_insert, mem_singleton] at hw ⊢
          rcases hw with rfl | rfl <;> simp
        have key' : ∀ w ∈ verts (nrm (τ' p.1) (τ' p.2)), τ' w ∈ verts (nrm p.1 p.2) := by
          intro w hw
          rw [verts_nrm, mem_insert, mem_singleton] at hw ⊢
          rcases hw with rfl | rfl <;> simp [u'.inv]
        simp only [es, eY, mem_insert, mem_singleton, ← hτ] at he he'
        rcases he with rfl | rfl <;> rcases he' with rfl | rfl
        · exact absurd rfl ne
        · exact ⟨τ' z, key' z hz, u'.inv z⟩
        · exact ⟨τ' z, key z hz, u'.inv z⟩
        · exact absurd rfl ne
      have gg2 : g ≠ g2 := fun q => g2n (q ▸ gα)
      have gg1 : g1 ≠ g := fun q => g1n (q ▸ gα')
      have meet : ∃ z, z ∈ verts g1 ∧ z ∈ verts g2 := by
        by_contra no
        refine ap ?_
        rw [apart2_iff, disjoint_left]
        exact fun z a b => no ⟨z, a, b⟩
      obtain ⟨z, z1, z2⟩ := meet
      obtain ⟨w, hw, e⟩ := swap g g2 gα' g2α' gg2 z z2
      exact mem_biUnion.2 ⟨(w, z), mem_product.2 ⟨vsub g gα hw, vsub g1 g1α z1⟩, mem_filter.2 ⟨hi, e⟩⟩
    refine (card_al_filter (fun α' => (es h α ∩ es h α').Nonempty ∧ Meet (es h α) (es h α'))
      (fun i => if i ∈ I' then 8 else 0) fun i hi => ?_).trans ?_
    · split_ifs with q
      · have := (card_le_card (s := univ.filter fun p : Fin N × Fin N =>
          (es h α ∩ es h (i, p)).Nonempty ∧ Meet (es h α) (es h (i, p)))
          (t := univ.filter fun p => (es h α ∩ es h (i, p)).Nonempty)
          (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩)).trans (per3 i hi)
        exact_mod_cast this
      · rw [filter_eq_empty_iff.2 fun p _ c => q (mem i hi p c), card_empty, Nat.cast_zero]
    · rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : ((At A' h).filter fun i => i ∈ I').card ≤ 16 :=
        (card_le_card fun i hi => (mem_filter.1 hi).2).trans I16
      have : (((At A' h).filter fun i => i ∈ I').card : ℝ) ≤ 16 := by exact_mod_cast this
      linarith
  clear_value c1 c2 cc c3 c4 base
  have m1 := mul_le_mul_of_nonneg_right n1 c10
  have m2 := mul_le_mul_of_nonneg_right n2 c20
  have m3 := mul_le_mul_of_nonneg_right n3 cc0
  have m4 := mul_le_mul_of_nonneg_right n4 c30
  rw [mul_comm c4]
  linarith

/-- **The second moment of the quadratic parts.** -/
theorem abs_ex_QQ_sub (b : Big N) (A A' : Finset ℕ) (AA : A = A' ∨ Disjoint A A') (h : List (Perm (Fin N)))
    (hl : h.length < N / 1000) (gd : Good N h) :
    |ex (hostGraph h) (fun σ => QA A h σ * QA A' h σ) -
        (if A = A' then 4 * ((al A h).card : ℝ) / ((N : ℝ) - 1 - h.length) ^ 2 else 0)| ≤
      100000000000000 * Rn N + 10 ^ 13 / (N : ℝ) ^ 2 * Bch A A' h := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  have s := sizes_of b hl.le
  have host := isHost_of_sched gd.1
  have reg := gd.2
  rw [← hR] at reg
  have htN : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast (show 1000 * h.length ≤ N by omega)
  have k0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - h.length with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have al1 : aA A h.length ≤ N / 1000 := (aA_bounds A _).2.trans (by linarith)
  have al2 : aA A' h.length ≤ N / 1000 := (aA_bounds A' _).2.trans (by linarith)
  have a10 := (aA_bounds A h.length).1
  have a20 := (aA_bounds A' h.length).1
  set D : ℕ × (Fin N × Fin N) → ℕ × (Fin N × Fin N) → Prop := fun α α' => α'.1 = α.1 ∧ es h α' = es h α with hD
  set E : ℕ × (Fin N × Fin N) → ℕ × (Fin N × Fin N) → ℝ := fun α α' =>
    ex (hostGraph h) (fun σ => mm j h α σ * mm j h α' σ) with hE
  have expand : ex (hostGraph h) (fun σ => QA A h σ * QA A' h σ) = ∑ α ∈ al A h, ∑ α' ∈ al A' h, E α α' := by
    rw [ex_congr (g := fun σ => ∑ α ∈ al A h, ∑ α' ∈ al A' h, mm j h α σ * mm j h α' σ)
      (fun σ _ => by unfold QA; rw [← hj, sum_mul_sum]), ex_sum]
    exact sum_congr rfl fun α _ => ex_sum _ _
  classical
  have split : ∑ α ∈ al A h, ∑ α' ∈ al A' h, E α α' =
      (∑ α ∈ al A h, ∑ α' ∈ (al A' h).filter (D α), E α α') +
      ∑ α ∈ al A h, ∑ α' ∈ (al A' h).filter (fun α' => ¬D α α'), E α α' := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun α _ => (sum_filter_add_sum_filter_not _ _ _).symm
  -- the diagonal
  have diag : |(∑ α ∈ al A h, ∑ α' ∈ (al A' h).filter (D α), E α α') -
      (if A = A' then 4 * ((al A h).card : ℝ) / j ^ 2 else 0)| ≤ 1000000 := by
    rcases eq_or_ne A A' with q | q
    swap
    · have dis : Disjoint A A' := AA.resolve_left q
      have z : ∑ α ∈ al A h, ∑ α' ∈ (al A' h).filter (D α), E α α' = 0 := by
        refine sum_eq_zero fun α hα => ?_
        rw [filter_eq_empty_iff.2, sum_empty]
        intro α' hα' c
        have m1 := (mem_filter.1 (mem_al hα).1).2
        have m2 := (mem_filter.1 (mem_al hα').1).2
        rw [c.1] at m2
        exact disjoint_left.1 dis m1 m2
      rw [z, if_neg q, sub_zero, abs_zero]; norm_num
    rw [if_pos q]
    have row : ∀ α ∈ al A h, |∑ α' ∈ (al A' h).filter (D α), E α α' - 4 / j ^ 2| ≤ 400000000 / j ^ 3 := by
      intro α hα
      obtain ⟨iA, il, c, a1, a2⟩ := mem_al hα
      have u := used_of_sched gd.1 il
      obtain ⟨ds, dc⟩ := diag_set (G := hostGraph h) u a1
      have img : (al A' h).filter (D α) = (univ.filter fun p' => eY (rnd h α.1) p' = eY (rnd h α.1) α.2).image
          (fun p' => (α.1, p')) := by
        ext α'
        rw [mem_filter, mem_image]
        constructor
        · rintro ⟨-, c1, c2⟩
          refine ⟨α'.2, mem_filter.2 ⟨mem_univ _, ?_⟩, Prod.ext c1.symm rfl⟩
          unfold es at c2; rw [c1] at c2; exact c2
        · rintro ⟨p', hp', rfl⟩
          have e := (mem_filter.1 hp').2
          refine ⟨mem_filter.2 ⟨mem_product.2 ⟨q ▸ iA, mem_univ _⟩, ?_⟩, rfl, e⟩
          have m : nrm p'.1 p'.2 ∈ eY (rnd h α.1) α.2 := by rw [← e]; exact mem_insert_self _ _
          have v : cY (hostGraph h) (rnd h α.1) p'.1 p'.2 = 1 := by
            rw [ds, mem_insert, mem_insert, mem_insert, mem_singleton] at hp'
            have sw : ∀ x y, cY (hostGraph h) (rnd h α.1) y x = cY (hostGraph h) (rnd h α.1) x y := by
              intro x y
              unfold cY gi
              exact congrArg₂ (· * ·) (if_congr ((hostGraph h).adj_comm y x) rfl rfl)
                (if_congr ((hostGraph h).adj_comm _ _) rfl rfl)
            rcases hp' with r | r | r | r <;> rw [r]
            · exact c
            · simp only []; rw [sw]; exact c
            · simp only []; rw [cY_tau u]; exact c
            · simp only []; rw [sw, cY_tau u]; exact c
          simp only []
          rw [v]; exact one_ne_zero
      have same : ∀ α' ∈ (al A' h).filter (D α), E α α' =
          ex (hostGraph h) (fun σ => (mm j h α σ) ^ 2) := by
        intro α' hα'
        obtain ⟨m, c1, c2⟩ := mem_filter.1 hα'
        simp only [hE]
        refine ex_congr fun σ _ => ?_
        have pr : ∀ β : ℕ × (Fin N × Fin N), β ∈ al A h ∨ β ∈ al A' h → mm j h β σ = ∏ e ∈ es h β, me j e σ := by
          intro β hβ
          have f : β.1 < h.length ∧ (hostGraph h).Adj β.2.1 β.2.2 := by
            rcases hβ with hβ | hβ <;> exact ⟨(mem_al hβ).2.1, (mem_al hβ).2.2.2.1⟩
          have ap := cY_apart (used_of_sched gd.1 f.1) f.2
          have ne : nrm β.2.1 β.2.2 ≠ nrm (rnd h β.1 β.2.1) (rnd h β.1 β.2.2) := fun w => ap.1 (by rw [w])
          unfold mm es eY
          rw [prod_pair ne]
        rw [pr α (Or.inl hα), pr α' (Or.inr m), c2, sq]
      have card : ((al A' h).filter (D α)).card = 4 := by
        rw [img, card_image_of_injective _ (fun x y e => (Prod.ext_iff.1 e).2), ds, dc]
      rw [sum_congr rfl same, sum_const, card, nsmul_eq_mul]
      have u1 := u.ne α.2.1
      have xy : α.2.1 ≠ rnd h α.1 α.2.2 := fun e => u.nadj α.2.2 (by rw [← e]; exact a1.symm)
      have yx : α.2.2 ≠ rnd h α.1 α.2.1 := fun e => u.nadj α.2.1 (e ▸ a1)
      have r := abs_ex_sq_sq host s b.even reg R0 RN a1 a2 u1.symm xy yx (u.ne α.2.2).symm
      rw [← hj] at r
      change |ex (hostGraph h) (fun σ => (mm j h α σ) ^ 2) - 1 / j ^ 2| ≤ 100000000 / j ^ 3 at r
      have e : ((4 : ℕ) : ℝ) * ex (hostGraph h) (fun σ => (mm j h α σ) ^ 2) - 4 / j ^ 2 =
          4 * (ex (hostGraph h) (fun σ => (mm j h α σ) ^ 2) - 1 / j ^ 2) := by push_cast; ring
      rw [e, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      refine (mul_le_mul_of_nonneg_left r (by norm_num)).trans (le_of_eq (by ring))
    have e : 4 * ((al A h).card : ℝ) / j ^ 2 = ∑ α ∈ al A h, 4 / j ^ 2 := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [e, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ row).trans ?_)
    rw [nsmul_eq_mul]
    have c := (card_al_le A h).trans (mul_le_mul_of_nonneg_right al1 (sq_nonneg (N : ℝ)))
    refine (mul_le_mul_of_nonneg_right c (div_nonneg (by norm_num) (pow_nonneg j0.le 3))).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (pow_pos j0 3)]
    have b3 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 3
    have z : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
    nlinarith
  -- the rest
  have rest : |∑ α ∈ al A h, ∑ α' ∈ (al A' h).filter (fun α' => ¬D α α'), E α α'| ≤
      50000000000000 * R + 10 ^ 13 / (N : ℝ) ^ 2 * Bch A A' h := by
    set K : ℝ := (al A' h).card * (10 ^ 19 * (R + 1) / (N : ℝ) ^ 6) +
      16 * N * aA A' h.length * (10 ^ 16 / (N : ℝ) ^ 5) + 33 * N * (10 ^ 13 / (N : ℝ) ^ 4) +
      8 * aA A' h.length * (10 ^ 16 / (N : ℝ) ^ 4) + 128 * (10 ^ 13 / (N : ℝ) ^ 3) with hK
    have row : ∀ α ∈ al A h, |∑ α' ∈ (al A' h).filter (fun α' => ¬D α α'), E α α'| ≤
        K + 10 ^ 13 / (N : ℝ) ^ 2 * ((al A' h).filter fun α' => α'.1 ≠ α.1 ∧ es h α = es h α').card := by
      intro α hα
      exact (abs_sum_le_sum_abs _ _).trans (rest_row b A A' h hl gd hα)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum row).trans ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    refine add_le_add ?_ (le_of_eq rfl)
    have K0 : 0 ≤ K := by
      rw [hK]; positivity
    have c1 := (card_al_le A h).trans (mul_le_mul_of_nonneg_right al1 (sq_nonneg (N : ℝ)))
    have c2 := (card_al_le A' h).trans (mul_le_mul_of_nonneg_right al2 (sq_nonneg (N : ℝ)))
    refine (mul_le_mul_of_nonneg_right c1 K0).trans ?_
    have Kb : K ≤ (N : ℝ) / 1000 * (N : ℝ) ^ 2 * (10 ^ 19 * (2 * R) / (N : ℝ) ^ 6) +
        16 * N * (N / 1000) * (10 ^ 16 / (N : ℝ) ^ 5) + 33 * N * (10 ^ 13 / (N : ℝ) ^ 4) +
        8 * (N / 1000) * (10 ^ 16 / (N : ℝ) ^ 4) + 128 * (10 ^ 13 / (N : ℝ) ^ 3) := by
      rw [hK]
      have r2 : 10 ^ 19 * (R + 1) / (N : ℝ) ^ 6 ≤ 10 ^ 19 * (2 * R) / (N : ℝ) ^ 6 :=
        div_le_div_of_nonneg_right (by linarith) (pow_nonneg hN0.le _)
      refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) ?_) le_rfl
      · exact mul_le_mul c2 r2 (div_nonneg (by positivity) (by positivity)) (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left al2 (by positivity)) (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left al2 (by norm_num)) (by positivity)
    refine (mul_le_mul_of_nonneg_left Kb (by positivity)).trans ?_
    have e : (N : ℝ) / 1000 * (N : ℝ) ^ 2 * ((N : ℝ) / 1000 * (N : ℝ) ^ 2 * (10 ^ 19 * (2 * R) / (N : ℝ) ^ 6) +
        16 * N * (N / 1000) * (10 ^ 16 / (N : ℝ) ^ 5) + 33 * N * (10 ^ 13 / (N : ℝ) ^ 4) +
        8 * (N / 1000) * (10 ^ 16 / (N : ℝ) ^ 4) + 128 * (10 ^ 13 / (N : ℝ) ^ 3)) =
        2 * 10 ^ 13 * R + 16 * 10 ^ 10 + 33 * 10 ^ 10 + 8 * 10 ^ 10 + 128 * 10 ^ 10 := by
      field_simp; ring
    rw [e]
    linarith
  rw [expand, split]
  have tri := abs_add_le ((∑ α ∈ al A h, ∑ α' ∈ (al A' h).filter (D α), E α α') -
    (if A = A' then 4 * ((al A h).card : ℝ) / j ^ 2 else 0))
    (∑ α ∈ al A h, ∑ α' ∈ (al A' h).filter (fun α' => ¬D α α'), E α α')
  rw [sub_add_eq_add_sub] at tri
  refine tri.trans ((add_le_add diag rest).trans ?_)
  linarith

end Schedules
