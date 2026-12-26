module

public import Resolutions.Even.Gaps

/-!
# The sets of gaps, with `4` or `7` elements, sum zero, each point in exactly three of them
-/

@[expose] public section

namespace Resolutions.EvenP

open Finset
open scoped Classical

theorem gaps_exist (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (two : ∀ h : H, h + h = 0)
    (cH5 : 5 ≤ Fintype.card H) (cH3 : Fintype.card H % 3 = 2) :
    ∃ U : Fin (2 * Fintype.card H + 2) → Finset (H × Q), (∀ i, (0 : H × Q) ∉ U i) ∧
      (∀ i, (U i).card = 4 ∨ (U i).card = 7) ∧ (∀ i, ∑ v ∈ U i, v = 0) ∧
      ∀ v : H × Q, v ≠ 0 → (univ.filter fun i => v ∈ U i).card = 3 := by
  obtain ⟨M, lines, disj, big⟩ := many_lines two
  set n := Fintype.card H with hn
  set m := (n - 5) / 3 with hm
  have m3 : 3 * m + 5 = n := by omega
  obtain ⟨Ks, -, cK⟩ : ∃ Ks ⊆ (univ : Finset (Fin 2 × {l // l ∈ M})), Ks.card = m := by
    refine exists_subset_card_eq ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    omega
  set cov : Fin 3 → H → Prop := fun c h => ∃ p ∈ Ks, p.1.castSucc = c ∧ h ∈ p.2.1 with hcov
  -- the quadruples
  set Ts : Finset (Fin 3 × H) := univ.filter fun x => x.2 ≠ 0 ∧ ¬cov x.1 x.2 with hTs
  have cT : Ts.card = 2 * n + 2 := by
    set Z : Finset (Fin 3 × H) := univ.image fun c => (c, 0) with hZ
    set Cv : Finset (Fin 3 × H) := Ks.biUnion fun p => p.2.1.image fun h => (p.1.castSucc, h) with hCv
    have cZ : Z.card = 3 := by
      rw [hZ, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, card_univ, Fintype.card_fin]
    have dC : (Ks : Set (Fin 2 × {l // l ∈ M})).PairwiseDisjoint fun p =>
        p.2.1.image fun h => (p.1.castSucc, h) := by
      intro p _ p' _ ne
      refine disjoint_left.2 fun x hx hx' => ne ?_
      obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
      obtain ⟨h', hh', e⟩ := mem_image.1 hx'
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext (Fin.castSucc_injective _ e1.symm) (Subtype.ext (by_contra fun q => ?_))
      exact disjoint_left.1 (disj _ p.2.2 _ p'.2.2 q) hh (e2 ▸ hh')
    have cC : Cv.card = 3 * m := by
      rw [hCv, card_biUnion dC]
      have : ∀ p ∈ Ks, (p.2.1.image fun h => (p.1.castSucc, h)).card = 3 := fun p _ => by
        rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).2]
        exact (lines _ p.2.2).1
      rw [sum_congr rfl this, sum_const, cK, smul_eq_mul, mul_comm]
    have dZ : Disjoint Z Cv := by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨c, -, rfl⟩ := mem_image.1 hx
      obtain ⟨p, -, h⟩ := mem_biUnion.1 hx'
      obtain ⟨h', hh', e⟩ := mem_image.1 h
      exact (lines _ p.2.2).2.1 ((Prod.mk.inj e).2 ▸ hh')
    have compl : Ts = univ \ (Z ∪ Cv) := by
      ext ⟨c, h⟩
      have z : (c, h) ∈ Z ↔ h = 0 := by
        rw [hZ, mem_image]
        constructor
        · rintro ⟨_, -, e⟩; exact ((Prod.mk.inj e).2).symm
        · exact fun e => ⟨c, mem_univ _, by rw [e]⟩
      have v : (c, h) ∈ Cv ↔ cov c h := by
        rw [hCv, mem_biUnion]
        constructor
        · rintro ⟨p, pK, q⟩
          obtain ⟨h', hh', e⟩ := mem_image.1 q
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          exact ⟨p, pK, e1, e2 ▸ hh'⟩
        · rintro ⟨p, pK, e1, e2⟩
          exact ⟨p, pK, mem_image.2 ⟨h, e2, by rw [e1]⟩⟩
      rw [mem_sdiff, mem_union, z, v, hTs, mem_filter]
      simp
    have s := card_sdiff_add_card_eq_card (subset_univ (Z ∪ Cv))
    rw [← compl, card_union_of_disjoint dZ, cZ, cC, card_univ, Fintype.card_prod, Fintype.card_fin, ← hn] at s
    omega
  -- the lines
  have h3 : ∀ p : {p // p ∈ Ks}, p.1.2.1.card = 3 := fun p => (lines _ p.1.2.2).1
  set line : Fin 3 ⊕ ({p // p ∈ Ks} × Q) → Finset (H × Q) :=
    Sum.elim (fun _ => base) fun y => lin y.1.1.2.1 (h3 y.1) y.2 with hline
  have line3 : ∀ l, (line l).card = 3 := by
    rintro (c | y)
    · show (base : Finset (H × Q)).card = 3
      unfold base
      rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, card_erase_of_mem (mem_univ _), card_univ]
      rfl
    · exact card_lin _ _ _
  have line0 : ∀ l, (0 : H × Q) ∉ line l := by
    rintro (c | y) h
    · exact ((mem_base _).1 h).2 rfl
    · exact (lines _ y.1.1.2.2).2.1 (lin_fst _ _ _ _ h)
  have linesum : ∀ l, ∑ v ∈ line l, v = 0 := by
    rintro (c | y)
    · show ∑ v ∈ (base : Finset (H × Q)), v = 0
      unfold base
      rw [sum_image fun a _ b _ h => (Prod.mk.inj h).2]
      have a : ∑ s ∈ univ.erase (0 : Q), s = 0 := by decide
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; exact sum_const_zero
      · rw [Prod.snd_sum]; exact a
    · exact sum_lin two _ (lines _ y.1.1.2.2) _
  -- attach a quadruple to each line
  set C : Fin 3 ⊕ ({p // p ∈ Ks} × Q) → Finset {x // x ∈ Ts} :=
    fun l => univ.filter fun t => ∀ v ∈ line l, v.1 ≠ t.1.2 with hC
  have cL : Fintype.card (Fin 3 ⊕ ({p // p ∈ Ks} × Q)) = 3 + 4 * m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, cK, Fintype.card_prod, ZMod.card]
    omega
  have cTs : Fintype.card {x // x ∈ Ts} = 2 * n + 2 := by rw [Fintype.card_coe, cT]
  have cC : ∀ l, 2 * n + 2 ≤ (C l).card + 9 := by
    intro l
    set bad : Finset (Fin 3 × H) := univ ×ˢ (line l).image Prod.fst with hbad
    have c9 : bad.card ≤ 9 := by
      rw [hbad, card_product, card_univ, Fintype.card_fin]
      have : ((line l).image Prod.fst).card ≤ 3 := card_image_le.trans_eq (line3 l)
      omega
    have compl : (univ.filter fun t : {x // x ∈ Ts} => t ∉ C l).card ≤ bad.card := by
      refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) fun _ _ _ _ e => Subtype.ext e
      have h := (mem_filter.1 ht).2
      have : ∃ v ∈ line l, v.1 = t.1.2 := by
        by_contra q
        exact h (mem_filter.2 ⟨mem_univ _, fun v hv e => q ⟨v, hv, e⟩⟩)
      obtain ⟨v, hv, e⟩ := this
      exact mem_product.2 ⟨mem_univ _, mem_image.2 ⟨v, hv, e⟩⟩
    have s := card_filter_add_card_filter_not (s := (univ : Finset {x // x ∈ Ts})) (fun t => t ∈ C l)
    rw [filter_mem_eq_inter, univ_inter, card_univ, cTs] at s
    omega
  have Tne : Nonempty {x // x ∈ Ts} := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨α, αC, αinj⟩ : ∃ α : Fin 3 ⊕ ({p // p ∈ Ks} × Q) → {x // x ∈ Ts}, (∀ l ∈ univ, α l ∈ C l) ∧
      ∀ l ∈ univ, ∀ l' ∈ univ, l ≠ l' → α l ≠ α l' := by
    refine Groups.ClosingProof.greedy_choice C (fun _ x _ y => x ≠ y) (fun _ _ _ _ h => h.symm) univ
      fun r _ Q' _ rQ f _ => ?_
    have h2 : Q'.card + 1 ≤ Fintype.card (Fin 3 ⊕ ({p // p ∈ Ks} × Q)) := by
      rw [← card_insert_of_notMem rQ]
      exact card_le_univ _
    rw [cL] at h2
    have := cC r
    refine lt_of_le_of_lt (le_trans (card_le_card (t := Q'.image f) fun c hc => ?_) card_image_le) (by omega)
    simp only [mem_filter] at hc
    obtain ⟨-, r', r'Q, h⟩ := hc
    exact mem_image.2 ⟨r', r'Q, (not_not.1 h).symm⟩
  have ainj : ∀ l l', α l = α l' → l = l' := fun l l' h => by
    by_contra ne
    exact αinj l (mem_univ _) l' (mem_univ _) ne h
  have away : ∀ l, ∀ v ∈ line l, v.1 ≠ (α l).1.2 := fun l => (mem_filter.1 (αC l (mem_univ _))).2
  -- the sets
  set U0 : {x // x ∈ Ts} → Finset (H × Q) := fun t => quad t.1.2 ∪ (univ.filter fun l => α l = t).biUnion line
    with hU0
  have shape : ∀ t, U0 t = quad t.1.2 ∨ ∃ l, α l = t ∧ U0 t = quad t.1.2 ∪ line l := by
    intro t
    by_cases h : ∃ l, α l = t
    · obtain ⟨l, hl⟩ := h
      refine Or.inr ⟨l, hl, ?_⟩
      have e : (univ.filter fun l => α l = t) = {l} := by
        ext l'
        rw [mem_filter, mem_singleton]
        exact ⟨fun h => ainj l' l (h.2.trans hl.symm), fun h => ⟨mem_univ _, h ▸ hl⟩⟩
      simp only [hU0, e, singleton_biUnion]
    · have e : (univ.filter fun l => α l = t) = ∅ := filter_eq_empty_iff.2 fun l _ hl => h ⟨l, hl⟩
      exact Or.inl (by simp only [hU0, e, biUnion_empty, union_empty])
  have quad4 : ∀ h : H, (quad h).card = 4 := by
    intro h
    unfold quad
    rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, card_univ]
    rfl
  have quadsum : ∀ h : H, ∑ v ∈ quad h, v = 0 := by
    intro h
    unfold quad
    rw [sum_image fun a _ b _ h => (Prod.mk.inj h).2]
    have a : ∑ s : Q, s = 0 := by decide
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      show ∑ _s : Q, h = 0
      rw [sum_const, card_univ, show Fintype.card Q = 2 * 2 from rfl, mul_smul, two_nsmul, two_nsmul, two]
    · rw [Prod.snd_sum]; exact a
  have dql : ∀ t l, α l = t → Disjoint (quad t.1.2) (line l) := by
    intro t l hl
    refine disjoint_left.2 fun v hv hv' => ?_
    exact away l v hv' (hl ▸ (mem_quad _ _).1 hv)
  have U00 : ∀ t, (0 : H × Q) ∉ U0 t := by
    intro t h
    rcases mem_union.1 h with h | h
    · exact (mem_filter.1 t.2).2.1 ((mem_quad _ _).1 h).symm
    · obtain ⟨l, -, m'⟩ := mem_biUnion.1 h
      exact line0 l m'
  have Ucard : ∀ t, (U0 t).card = 4 ∨ (U0 t).card = 7 := by
    intro t
    rcases shape t with e | ⟨l, hl, e⟩
    · exact Or.inl (e ▸ quad4 _)
    · refine Or.inr ?_
      rw [e, card_union_of_disjoint (dql t l hl), quad4, line3]
  have Usum : ∀ t, ∑ v ∈ U0 t, v = 0 := by
    intro t
    rcases shape t with e | ⟨l, hl, e⟩
    · rw [e]; exact quadsum _
    · rw [e, sum_union (dql t l hl), quadsum, linesum, add_zero]
  have count : ∀ v : H × Q, v ≠ 0 → (univ.filter fun t => v ∈ U0 t).card = 3 := by
    intro v v0
    have split : (univ.filter fun t => v ∈ U0 t).card =
        (univ.filter fun t : {x // x ∈ Ts} => t.1.2 = v.1).card + (univ.filter fun l => v ∈ line l).card := by
      have e : (univ.filter fun t => v ∈ U0 t) = (univ.filter fun t : {x // x ∈ Ts} => t.1.2 = v.1) ∪
          (univ.filter fun l => v ∈ line l).image α := by
        ext t
        simp only [hU0, mem_filter, mem_univ, true_and, mem_union, mem_quad, mem_biUnion, mem_image]
        constructor
        · rintro (h | ⟨l, a, b⟩)
          · exact Or.inl h.symm
          · exact Or.inr ⟨l, b, a⟩
        · rintro (h | ⟨l, b, a⟩)
          · exact Or.inl h.symm
          · exact Or.inr ⟨l, a, b⟩
      have d : Disjoint (univ.filter fun t : {x // x ∈ Ts} => t.1.2 = v.1)
          ((univ.filter fun l => v ∈ line l).image α) := by
        refine disjoint_left.2 fun t a b => ?_
        obtain ⟨l, hl, rfl⟩ := mem_image.1 b
        exact away l v (mem_filter.1 hl).2 (mem_filter.1 a).2.symm
      rw [e, card_union_of_disjoint d, card_image_of_injective _ fun a b h => ainj a b h]
    have ct : (univ.filter fun t : {x // x ∈ Ts} => t.1.2 = v.1).card = (Ts.filter fun x => x.2 = v.1).card := by
      refine card_bij (fun t _ => t.1) (fun t ht => mem_filter.2 ⟨t.2, (mem_filter.1 ht).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) fun x hx => ?_
      obtain ⟨a, b⟩ := mem_filter.1 hx
      exact ⟨⟨x, a⟩, mem_filter.2 ⟨mem_univ _, b⟩, rfl⟩
    have cl : (univ.filter fun l => v ∈ line l).card =
        (univ.filter fun _c : Fin 3 => v ∈ (base : Finset (H × Q))).card +
          ∑ p : {p // p ∈ Ks}, (univ.filter fun s => v ∈ lin p.1.2.1 (h3 p) s).card := by
      rw [card_filter, Fintype.sum_sum_type, card_filter, Fintype.sum_prod_type]
      congr 1
      refine sum_congr rfl fun p _ => ?_
      rw [card_filter]
      rfl
    rw [split, ct, cl]
    by_cases h0 : v.1 = 0
    · have v2 : v.2 ≠ 0 := fun h => v0 (Prod.ext h0 h)
      have a : (Ts.filter fun x => x.2 = v.1) = ∅ :=
        filter_eq_empty_iff.2 fun x hx e => (mem_filter.1 hx).2.1 (e.trans h0)
      have b : ∀ p : {p // p ∈ Ks}, (univ.filter fun s => v ∈ lin p.1.2.1 (h3 p) s) = ∅ := fun p =>
        filter_eq_empty_iff.2 fun s _ h => (lines _ p.1.2.2).2.1 (h0 ▸ lin_fst _ _ _ _ h)
      have c : (univ.filter fun _c : Fin 3 => v ∈ (base : Finset (H × Q))) = univ :=
        filter_true_of_mem fun _ _ => (mem_base v).2 ⟨h0, v2⟩
      simp only [a, b, c, card_empty, sum_const_zero, add_zero, zero_add, card_univ, Fintype.card_fin]
    · have a : (univ.filter fun _c : Fin 3 => v ∈ (base : Finset (H × Q))) = ∅ :=
        filter_eq_empty_iff.2 fun _ _ h => h0 ((mem_base v).1 h).1
      have b : ∀ p : {p // p ∈ Ks}, (univ.filter fun s => v ∈ lin p.1.2.1 (h3 p) s).card =
          if v.1 ∈ p.1.2.1 then 1 else 0 := by
        intro p
        split_ifs with q
        · exact one_line _ _ _ q
        · rw [card_eq_zero, filter_eq_empty_iff]
          exact fun s _ h => q (lin_fst _ _ _ _ h)
      have c : ∑ p : {p // p ∈ Ks}, (if v.1 ∈ p.1.2.1 then 1 else 0) = (Ks.filter fun p => v.1 ∈ p.2.1).card := by
        rw [card_filter]
        exact sum_coe_sort Ks fun p => if v.1 ∈ p.2.1 then 1 else 0
      have d : (Ks.filter fun p => v.1 ∈ p.2.1).card = (univ.filter fun c => cov c v.1).card := by
        refine card_bij (fun p _ => p.1.castSucc) (fun p hp => ?_) (fun p hp p' hp' e => ?_) fun c hc => ?_
        · obtain ⟨x, y⟩ := mem_filter.1 hp
          exact mem_filter.2 ⟨mem_univ _, p, x, rfl, y⟩
        · refine Prod.ext (Fin.castSucc_injective _ e) (Subtype.ext (by_contra fun q => ?_))
          exact disjoint_left.1 (disj _ p.2.2 _ p'.2.2 q) (mem_filter.1 hp).2 (mem_filter.1 hp').2
        · obtain ⟨p, x, y, z⟩ := (mem_filter.1 hc).2
          exact ⟨p, mem_filter.2 ⟨x, z⟩, y⟩
      have e : (Ts.filter fun x => x.2 = v.1).card = (univ.filter fun c => ¬cov c v.1).card := by
        refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x hx y hy q => ?_) fun c hc => ?_
        · obtain ⟨t, q⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨mem_univ _, q ▸ (mem_filter.1 t).2.2⟩
        · exact Prod.ext q ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
        · exact ⟨(c, v.1), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h0, (mem_filter.1 hc).2⟩, rfl⟩, rfl⟩
      have s := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3))) (fun c => cov c v.1)
      rw [card_univ, Fintype.card_fin] at s
      rw [a, sum_congr rfl fun p _ => b p, c, d, e, card_empty]
      omega
  -- the numbering
  have num : Fin (2 * n + 2) ≃ {x // x ∈ Ts} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, cTs])
  refine ⟨fun i => U0 (num i), fun i => U00 _, fun i => Ucard _, fun i => Usum _, fun v v0 => ?_⟩
  refine Eq.trans ?_ (count v v0)
  refine card_bij (fun i _ => num i) (fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩)
    (fun _ _ _ _ h => num.injective h) fun t ht => ?_
  exact ⟨num.symm t, mem_filter.2 ⟨mem_univ _, by show v ∈ U0 (num (num.symm t)); rw [num.apply_symm_apply]; exact (mem_filter.1 ht).2⟩,
    num.apply_symm_apply t⟩

end Resolutions.EvenP
