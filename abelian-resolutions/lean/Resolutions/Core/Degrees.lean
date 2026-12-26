module

public import Resolutions.Core.Complete

/-!
# The degrees of the remaining hypergraph
-/

@[expose] public section

namespace Resolutions.Cor

open Finset Inst
open scoped Classical

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {V : Finset W} {E : Finset (Finset W)} {U : ι → Finset W} {d : Draw W ι} {P : ι → Finset (Finset W)} {K : ℕ}

theorem card_not {β : Type} [Fintype β] (p : β → Prop) [DecidablePred p] [DecidablePred fun x => ¬p x] :
    (univ.filter p).card + (univ.filter fun x => ¬p x).card = Fintype.card β := by
  rw [← card_univ, card_filter_add_card_filter_not]

/-- The assignments whose resources all remain. -/
def Full (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) (d : Draw W ι) (P : ι → Finset (Finset W)) (f : ι × {e // e ∈ E}) :
    Prop := ∀ u, Inc f u → u ∈ RS V E U d P

theorem full_iff {f : ι × {e // e ∈ E}} : Full V E U d P f ↔ COk d P f.2.1 ∧ ∀ v ∈ f.2.1, POk V U d P f.1 v := by
  constructor
  · exact fun h => ⟨mem_inl.1 (h (.inl f.2) rfl), fun v hv => mem_inr.1 (h (.inr (f.1, v)) ⟨rfl, hv⟩)⟩
  · rintro ⟨h1, h2⟩ (e | ⟨i, v⟩) h
    · have h : e = f.2 := h
      rw [h]; exact mem_inl.2 h1
    · obtain ⟨h3, h4⟩ := h
      have h3 : i = f.1 := h3
      rw [h3]; exact mem_inr.2 (h2 v h4)

/-- Bounds for what is missing: `b₁` indices for a point, `b₂` blocks for a point, `b₃` points for an index. -/
structure Miss (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) (d : Draw W ι) (P : ι → Finset (Finset W)) (b₁ b₂ b₃ : ℕ) :
    Prop where
  ind : ∀ v ∈ V, (univ.filter fun i => ¬POk V U d P i v).card ≤ b₁
  cel : ∀ v, (E.filter fun e => v ∈ e ∧ ¬COk d P e).card ≤ b₂
  nam : ∀ i, (V.filter fun v => ¬POk V U d P i v).card ≤ b₃

variable {b₁ b₂ b₃ : ℕ}

theorem deg_cell (B : Base K V E U d P) (X : Miss V E U d P b₁ b₂ b₃) {e : {e // e ∈ E}} (he : COk d P e.1) :
    Fintype.card ι ≤ (univ.filter fun f : ι × {e // e ∈ E} => Inc f (.inl e) ∧ Full V E U d P f).card + 3 * b₁ := by
  have h1 : (univ.filter fun i : ι => ¬∀ v ∈ e.1, POk V U d P i v).card ≤ 3 * b₁ := by
    have sub : (univ.filter fun i : ι => ¬∀ v ∈ e.1, POk V U d P i v) ⊆ e.1.biUnion fun v => univ.filter fun i => ¬POk V U d P i v := by
      intro i hi
      have hi := (mem_filter.1 hi).2
      push Not at hi
      obtain ⟨v, hv, hi⟩ := hi
      exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    obtain ⟨h1, h3, -⟩ := B.set.sys.triple e.1 e.2
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ b₁ fun v hv => X.ind _ (h1 hv)).trans ?_)
    rw [h3]
  have h2 := card_not fun i : ι => ∀ v ∈ e.1, POk V U d P i v
  have h3 : (univ.filter fun i : ι => ∀ v ∈ e.1, POk V U d P i v).card ≤
      (univ.filter fun f : ι × {e // e ∈ E} => Inc f (.inl e) ∧ Full V E U d P f).card := by
    refine card_le_card_of_injOn (fun i => (i, e)) (fun i hi => ?_) fun i _ j _ h => congrArg Prod.fst h
    exact mem_filter.2 ⟨mem_univ _, rfl, full_iff.2 ⟨he, (mem_filter.1 hi).2⟩⟩
  omega

theorem deg_pair (B : Base K V E U d P) (X : Miss V E U d P b₁ b₂ b₃) {i : ι} {v : W} (h : POk V U d P i v) :
    Fintype.card ι ≤ (univ.filter fun f : ι × {e // e ∈ E} => Inc f (.inr (i, v)) ∧ Full V E U d P f).card + (K + b₂ + b₃) := by
  have G : Geo E := geo_of fun t ht => (B.set.sys.triple t ht).2
  have h0 : (univ.filter fun e : {e // e ∈ E} => v ∈ e.1 ∧ Full V E U d P (i, e)).card ≤
      (univ.filter fun f : ι × {e // e ∈ E} => Inc f (.inr (i, v)) ∧ Full V E U d P f).card := by
    refine card_le_card_of_injOn (fun e => (i, e)) (fun e he => ?_) fun e _ e' _ h => congrArg Prod.snd h
    obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
    exact mem_filter.2 ⟨mem_univ _, ⟨rfl, h1⟩, h2⟩
  have h1 : (univ.filter fun e : {e // e ∈ E} => v ∈ e.1 ∧ Full V E U d P (i, e)).card =
      (E.filter fun e => v ∈ e ∧ COk d P e ∧ ∀ v ∈ e, POk V U d P i v).card := by
    rw [← sub_card (E := E) fun e => v ∈ e ∧ COk d P e ∧ ∀ v ∈ e, POk V U d P i v]
    congr 1
    ext e
    rw [mem_filter, mem_filter, full_iff]
  have sub : (E.filter fun e => v ∈ e) ⊆ (E.filter fun e => v ∈ e ∧ COk d P e ∧ ∀ v ∈ e, POk V U d P i v) ∪
      ((E.filter fun e => v ∈ e ∧ ¬COk d P e) ∪ E.filter fun e => v ∈ e ∧ ∃ x ∈ V.filter fun x => ¬POk V U d P i x, x ≠ v ∧ x ∈ e) := by
    intro e he
    obtain ⟨hE, hv⟩ := mem_filter.1 he
    by_cases c : COk d P e
    · by_cases q : ∀ v ∈ e, POk V U d P i v
      · exact mem_union_left _ (mem_filter.2 ⟨hE, hv, c, q⟩)
      · push Not at q
        obtain ⟨x, hx, q⟩ := q
        refine mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hE, hv, x, mem_filter.2 ⟨?_, q⟩, fun z => q (z ▸ h), hx⟩))
        exact (B.set.sys.triple e hE).1 hx
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hE, hv, c⟩))
  have h2 := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add (X.cel v) ((card_through G v _).trans (X.nam i)))) _))
  have h3 := B.set.gaps.name v h.1.1
  have h4 := B.set.gaps.name_le v h.1.1
  have h5 : deg E v = (E.filter fun e => v ∈ e).card := rfl
  omega

/-- The number of all the resources: the blocks, and the pairs `(i, v)` with `v ∈ V \ U i`. -/
theorem card_pairs (B : Base K V E U d P) : ∑ i, (V \ U i).card = 3 * E.card := by
  have G : Geo E := geo_of fun t ht => (B.set.sys.triple t ht).2
  rw [← sum_deg G (Subset.refl E)]
  have h1 : ∀ i, (V \ U i).card = ∑ v, if v ∈ V \ U i then 1 else 0 := fun i => by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [sum_congr rfl fun i _ => h1 i, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ V
  · have h2 := B.set.gaps.name v hv
    have h3 : (univ.filter fun i => v ∈ U i).card + ∑ i, (if v ∈ V \ U i then 1 else 0) = Fintype.card ι := by
      rw [card_filter, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
      refine sum_congr rfl fun i _ => ?_
      by_cases u : v ∈ U i
      · rw [if_pos u, if_neg fun h => (mem_sdiff.1 h).2 u]
      · rw [if_neg u, if_pos (mem_sdiff.2 ⟨hv, u⟩)]
    omega
  · rw [sum_eq_zero fun i _ => if_neg fun h => hv (mem_sdiff.1 h).1]
    by_contra q
    obtain ⟨e, he, h⟩ := deg_ne.1 (Ne.symm q)
    exact hv ((B.set.sys.triple e he).1 h)

/-- The admissible resources. -/
noncomputable def Adm (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) : Finset (Res E ι) :=
  (univ : Finset {e // e ∈ E}).disjSum ((univ : Finset ι).biUnion fun i => (V \ U i).image fun v => (i, v))

theorem card_Adm (B : Base K V E U d P) : (Adm V E U).card = 4 * E.card := by
  unfold Adm
  rw [card_disjSum, card_univ, Fintype.card_coe, card_biUnion]
  · have h : ∀ i, ((V \ U i).image fun v => (i, v)).card = (V \ U i).card := fun i =>
      card_image_of_injective _ fun a b h => congrArg Prod.snd h
    rw [sum_congr rfl fun i _ => h i, card_pairs B]; ring
  · intro i _ j _ ne
    refine disjoint_left.2 fun p hp hp' => ne ?_
    obtain ⟨v, _, rfl⟩ := mem_image.1 hp
    obtain ⟨v', _, e⟩ := mem_image.1 hp'
    exact (congrArg Prod.fst e).symm

theorem mem_Adm_inr {i : ι} {v : W} : (.inr (i, v) : Res E ι) ∈ Adm V E U ↔ v ∈ V ∧ v ∉ U i := by
  simp [Adm]

theorem RS_Adm : RS V E U d P ⊆ Adm V E U := by
  rintro (e | ⟨i, v⟩) h
  · exact inl_mem_disjSum.2 (mem_univ _)
  · exact mem_Adm_inr.2 (mem_inr.1 h).1

/-- The number of the remaining resources. -/
theorem card_RS (B : Base K V E U d P) (X : Miss V E U d P b₁ b₂ b₃) (hι : Fintype.card ι ≤ Fintype.card W) :
    4 * E.card ≤ (RS V E U d P).card + Fintype.card W * (b₂ + b₃) := by
  have G : Geo E := geo_of fun t ht => (B.set.sys.triple t ht).2
  have h1 := card_sdiff_add_card_eq_card (RS_Adm (V := V) (E := E) (U := U) (d := d) (P := P))
  rw [card_Adm B] at h1
  have sub : Adm V E U \ RS V E U d P ⊆ ((univ.filter fun e : {e // e ∈ E} => ¬COk d P e.1).image Sum.inl) ∪
        (univ : Finset ι).biUnion fun i => (V.filter fun v => ¬POk V U d P i v).image fun v => .inr (i, v) := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
    rcases u with e | ⟨i, v⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, fun h => h2 (mem_inl.2 h)⟩))
    · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨v, mem_filter.2 ⟨(mem_Adm_inr.1 h1).1,
        fun h => h2 (mem_inr.2 h)⟩, rfl⟩⟩)
  have h2 := (card_le_card sub).trans (card_union_le _ _)
  have h3 : ((univ.filter fun e : {e // e ∈ E} => ¬COk d P e.1).image (Sum.inl : _ → Res E ι)).card ≤ Fintype.card W * b₂ := by
    refine card_image_le.trans ?_
    rw [sub_card (E := E) fun e => ¬COk d P e]
    refine cells_card G (filter_subset _ _) fun v => le_trans (card_le_card fun e he => ?_) (X.cel v)
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact mem_filter.2 ⟨h3, h2, h4⟩
  have h4 : ((univ : Finset ι).biUnion fun i => (V.filter fun v => ¬POk V U d P i v).image fun v => (.inr (i, v) : Res E ι)).card ≤
      Fintype.card W * b₃ := by
    refine (card_biUnion_le_card_mul _ _ b₃ fun i _ => card_image_le.trans (X.nam i)).trans ?_
    rw [card_univ]
    exact Nat.mul_le_mul_right _ hι
  rw [Nat.mul_add]
  omega

/-- What is missing. -/
theorem miss (B : Base K V E U d P) {e₀ r pc pn : ℕ} (h₀ : ∀ v ∈ V, deg d.E₀ v ≤ e₀)
    (r₁ : ∀ v, (univ.filter fun i => v ∈ d.R i).card ≤ r) (r₂ : ∀ i, (d.R i).card ≤ r) (p₁ : ∀ i, (P i).card ≤ pc)
    (p₂ : ∀ v, ∑ i, deg (P i) v ≤ pn) : Miss V E U d P (K + r + pn) (e₀ + pn) (K + r + 3 * pc) := by
  have G : Geo E := geo_of fun t ht => (B.set.sys.triple t ht).2
  refine ⟨fun v hv => ?_, fun v => ?_, fun i => ?_⟩
  · have h1 := count_indices B hv
    have h2 := card_not fun i : ι => POk V U d P i v
    simp only [mem_inr] at h1
    have h3 := B.set.gaps.name_le v hv
    have h4 := r₁ v
    have h5 := p₂ v
    omega
  · by_cases hv : v ∈ V
    · have h1 : (E.filter fun e => v ∈ e ∧ ¬COk d P e).card ≤ deg (d.E₀ ∪ univ.biUnion P) v := by
        refine card_le_card fun e he => ?_
        obtain ⟨-, h2, h3⟩ := mem_filter.1 he
        exact mem_filter.2 ⟨by by_contra q; exact h3 (cok_iff.2 q), h2⟩
      rw [deg_used B] at h1
      have h4 := h₀ v hv
      have h5 := p₂ v
      omega
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun e he h => hv ((B.set.sys.triple e he).1 h.1))]
      exact Nat.zero_le _
  · have sub : (V.filter fun v => ¬POk V U d P i v) ⊆ U i ∪ d.R i ∪ univ.filter fun v => deg (P i) v ≠ 0 := by
      intro v hv
      by_contra q
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at q
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact h2 ⟨⟨h1, q.1.1⟩, q.1.2, q.2⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (B.set.gaps.size i) (r₂ i))) ((names_card G ((B.blocks i).trans sdiff_subset)).trans
        (Nat.mul_le_mul_left _ (p₁ i)))))

/-! ## The hypergraph -/

/-- The four resources of an assignment, given a numbering of the points of the blocks. -/
def rs (num : ∀ e : {e // e ∈ E}, Fin 3 ≃ {v // v ∈ e.1}) (f : ι × {e // e ∈ E}) : Fin 4 → Res E ι :=
  Fin.cons (.inl f.2) fun k => .inr (f.1, (num f.2 k).1)

variable (num : ∀ e : {e // e ∈ E}, Fin 3 ≃ {v // v ∈ e.1})

theorem rs_inc {f : ι × {e // e ∈ E}} {u : Res E ι} : (∃ k, rs num f k = u) ↔ Inc f u := by
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.cases ?_ (fun k => ?_) k
    · exact rfl
    · exact ⟨rfl, (num f.2 k).2⟩
  · intro h
    rcases u with e | ⟨i, v⟩
    · have h : e = f.2 := h
      exact ⟨0, by rw [h]; rfl⟩
    · obtain ⟨h1, h2⟩ := h
      have h1 : i = f.1 := h1
      refine ⟨((num f.2).symm ⟨v, h2⟩).succ, ?_⟩
      show (.inr (f.1, (num f.2 ((num f.2).symm ⟨v, h2⟩)).1) : Res E ι) = _
      rw [Equiv.apply_symm_apply, h1]

theorem rs_inj (f : ι × {e // e ∈ E}) : Function.Injective (rs num f) := by
  intro k k'
  refine Fin.cases (fun h => ?_) (fun k h => ?_) k
  · revert h
    refine Fin.cases (fun _ => rfl) (fun k' h => ?_) k'
    exact absurd h (by simp [rs])
  · revert h
    refine Fin.cases (fun h => ?_) (fun k' h => ?_) k'
    · exact absurd h (by simp [rs])
    · have h : (.inr (f.1, (num f.2 k).1) : Res E ι) = .inr (f.1, (num f.2 k').1) := h
      have := congrArg Prod.snd (Sum.inr.inj h)
      rw [(num f.2).injective (Subtype.ext this)]

/-- Two common resources determine the assignment. -/
theorem inc_two (G : Geo E) {f f' : ι × {e // e ∈ E}} {u u' : Res E ι} (ne : u ≠ u') (h1 : Inc f u) (h2 : Inc f u') (h3 : Inc f' u)
    (h4 : Inc f' u') : f = f' := by
  rcases u with e | ⟨i, v⟩ <;> rcases u' with e' | ⟨i', v'⟩
  · exact absurd (by rw [show e = f.2 from h1, show e' = f.2 from h2]) ne
  · exact Prod.ext ((show i' = f.1 from h2.1).symm.trans h4.1) ((show e = f.2 from h1).symm.trans h3)
  · exact Prod.ext ((show i = f.1 from h1.1).symm.trans h3.1) ((show e' = f.2 from h2).symm.trans h4)
  · have a : i = f.1 := h1.1
    have b : i' = f.1 := h2.1
    have vv : v ≠ v' := fun q => ne (by rw [a, b, q])
    exact Prod.ext (a.symm.trans h3.1) (Subtype.ext (G.lin _ f.2.2 _ f'.2.2 v v' vv h1.2 h2.2 h3.2 h4.2))

/-- The hypergraph of the remaining assignments. -/
noncomputable def HH (G : Geo E) (V : Finset W) (U : ι → Finset W) (d : Draw W ι) (P : ι → Finset (Finset W)) :
    Groups.Hyp {u // u ∈ RS V E U d P} {f : ι × {e // e ∈ E} // Full V E U d P f} where
  inc f k := ⟨rs num f.1 k, f.2 _ ((rs_inc num).1 ⟨k, rfl⟩)⟩
  inj f k k' h := rs_inj num f.1 (congrArg Subtype.val h)
  lin f f' ne i i' j j' h1 h2 := by
    have h1 : rs num f.1 i = rs num f'.1 i' := congrArg Subtype.val h1
    have h2 : rs num f.1 j = rs num f'.1 j' := congrArg Subtype.val h2
    by_contra q
    refine ne (Subtype.ext (inc_two G (fun z => q (rs_inj num f.1 z)) ((rs_inc num).1 ⟨i, rfl⟩) ((rs_inc num).1 ⟨j, rfl⟩)
      ((rs_inc num).1 ⟨i', h1.symm⟩) ((rs_inc num).1 ⟨j', h2.symm⟩)))

theorem HH_inc {G : Geo E} {f : {f : ι × {e // e ∈ E} // Full V E U d P f}} {u : {u // u ∈ RS V E U d P}} :
    (∃ k, (HH num G V U d P).inc f k = u) ↔ Inc f.1 u.1 := by
  rw [← rs_inc num]
  exact exists_congr fun k => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem HH_mat {G : Geo E} {Q : Finset {f : ι × {e // e ∈ E} // Full V E U d P f}} (h : (HH num G V U d P).Matching Q) :
    Mat V E U d P (Q.image Subtype.val) := by
  refine ⟨fun f hf => ?_, fun f hf f' hf' ne u h1 h2 => ?_⟩
  · obtain ⟨q, _, rfl⟩ := mem_image.1 hf
    exact q.2
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hf
    obtain ⟨q', hq', rfl⟩ := mem_image.1 hf'
    obtain ⟨k, hk⟩ := (HH_inc num (G := G) (u := ⟨u, q.2 u h1⟩)).2 h1
    obtain ⟨k', hk'⟩ := (HH_inc num (G := G) (u := ⟨u, q.2 u h1⟩)).2 h2
    exact h q hq q' hq' (fun z => ne (by rw [z])) k k' (hk.trans hk'.symm)

theorem HH_cov {G : Geo E} {Q : Finset {f : ι × {e // e ∈ E} // Full V E U d P f}} {u : {u // u ∈ RS V E U d P}} :
    (HH num G V U d P).Covers Q u ↔ ∃ f ∈ Q.image Subtype.val, Inc f u.1 := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f.1, mem_image_of_mem _ hf, (HH_inc num).1 h⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hf
    exact ⟨q, hq, (HH_inc num).2 h⟩

end Resolutions.Cor
