module

public import HamiltonDecompositions.LemmaHType

/-!
# Lemma H, combinatorial part: the types after the removal of an edge
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem)
open scoped Classical

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {S T U : Finset α} {M₁ M₂ : Perm α} {u v : α}

/-- The half-sizes of the components. -/
def typ (S : Finset α) (M₁ M₂ : Perm α) : Multiset ℕ := (comps S M₁ M₂).val.map fun T => T.card / 2

/-- The half-sizes of the components other than `O`. -/
def rho (S : Finset α) (M₁ M₂ : Perm α) (O : Finset α) : Multiset ℕ :=
  ((comps S M₁ M₂).erase O).val.map fun T => T.card / 2

theorem comp_card (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hT : T ∈ comps S M₁ M₂) : ∃ c, 0 < c ∧ T.card = 2 * c := by
  obtain ⟨hTS, hT⟩ := mem_comps.1 hT
  obtain ⟨v, hv⟩ := hT.1
  obtain ⟨a, x, y, c⟩ := exists_coord h₁ h₂ (hTS hv)
  rw [hT.eq c.isMin hv c.v_mem]
  exact ⟨a, c.pos, c.card_orb⟩

variable {a : ℕ} {x y : ℕ → α}

theorem typ_eq (c : Coord M₁ M₂ v a x y) (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S) :
    typ S M₁ M₂ = a ::ₘ rho S M₁ M₂ (orb a x y) := by
  unfold typ rho
  have h := c.mem_comps h₁ h₂ hv
  have e : (comps S M₁ M₂).val = orb a x y ::ₘ ((comps S M₁ M₂).erase (orb a x y)).val := by
    rw [erase_val, Multiset.cons_erase h]
  conv_lhs => rw [e]
  rw [Multiset.map_cons, c.card_orb, Nat.mul_div_cancel_left _ (by norm_num)]

/-- `u` is in another component: the two components are merged. -/
theorem typ_merge (c : Coord M₁ M₂ v a x y) (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S)
    (hT : T ∈ (comps S M₁ M₂).erase (orb a x y)) (huT : u ∈ T) :
    typ (S \ {v, u}) (del M₁ v u) (del M₂ v u) =
      (a + T.card / 2 - 1) ::ₘ (rho S M₁ M₂ (orb a x y)).erase (T.card / 2) := by
  obtain ⟨hTO, hTc⟩ := mem_erase.1 hT
  obtain ⟨hTS, hTm⟩ := mem_comps.1 hTc
  have hOc := c.mem_comps h₁ h₂ hv
  have hOS := c.sub h₁ h₂ hv
  have hu : u ∈ S := hTS huT
  have hdisj : Disjoint (orb a x y) T := by
    rw [Finset.disjoint_left]; intro z hz hz'; exact hTO (hTm.eq c.isMin hz' hz)
  have huO : u ∉ orb a x y := fun e => Finset.disjoint_left.1 hdisj e huT
  have hvT : v ∉ T := fun e => Finset.disjoint_left.1 hdisj c.v_mem e
  have hvu : v ≠ u := fun e => huO (e ▸ c.v_mem)
  have hM₁ : M₁ v ≠ u := fun e => huO (e ▸ c.isMin.2.1 v c.v_mem)
  have hM₂ : M₂ v ≠ u := fun e => huO (e ▸ c.isMin.2.2.1 v c.v_mem)
  obtain ⟨t, ht0, ht⟩ := comp_card h₁ h₂ hTc
  set W := (orb a x y ∪ T) \ {v, u} with hW
  have hxu : ∀ l < a, x l ≠ u := fun l hl e => huO (e ▸ c.mem_orb.2 (Or.inl ⟨l, hl, rfl⟩))
  have hyu : ∀ l < a, y l ≠ u := fun l hl e => huO (e ▸ c.mem_orb.2 (Or.inr ⟨l, hl, rfl⟩))
  have hWmin : IsMin (del M₁ v u) (del M₂ v u) W := by
    refine min_del h₁ h₂ hv hu hvu hM₁ hM₂ (c.isMin.2.1.union hTm.2.1) (c.isMin.2.2.1.union hTm.2.2.1)
      (mem_union_left _ c.v_mem) (mem_union_right _ huT) ?_ ?_ ?_
    · intro R hR hne c1 c2
      by_cases h : (R ∩ orb a x y).Nonempty
      · left
        have := c.isMin.2.2.2 _ inter_subset_right h (c1.inter c.isMin.2.1) (c2.inter c.isMin.2.2.1)
        have hv' := c.v_mem
        rw [← this] at hv'
        exact (mem_inter.1 hv').1
      · right
        have h' : (R ∩ T).Nonempty := by
          obtain ⟨z, hz⟩ := hne
          rcases mem_union.1 (hR hz) with e | e
          · exact absurd ⟨z, mem_inter.2 ⟨hz, e⟩⟩ h
          · exact ⟨z, mem_inter.2 ⟨hz, e⟩⟩
        have := hTm.2.2.2 _ inter_subset_right h' (c1.inter hTm.2.1) (c2.inter hTm.2.2.1)
        rw [← this] at huT
        exact (mem_inter.1 huT).1
    · intro R hR c1 c2 hvR huR
      have e1 := c.isMin.2.2.2 _ inter_subset_right ⟨v, mem_inter.2 ⟨hvR, c.v_mem⟩⟩ (c1.inter c.isMin.2.1)
        (c2.inter c.isMin.2.2.1)
      have e2 := hTm.2.2.2 _ inter_subset_right ⟨u, mem_inter.2 ⟨huR, huT⟩⟩ (c1.inter hTm.2.1) (c2.inter hTm.2.2.1)
      refine Subset.antisymm hR (union_subset ?_ ?_)
      · rw [← e1]; exact inter_subset_left
      · rw [← e2]; exact inter_subset_left
    · intro R _ c1 c2 h0
      rw [c.m2v]
      have hp := c.pos
      exact c.path h₁ h₂ hv hu hvu hM₁ hM₂ c1 c2 h0 (m := a - 1) (by omega) (fun l _ hl => hxu l (by omega))
        (fun l _ hl => hyu l (by omega)) (a - 1) le_rfl
  have hM₁W : M₁ v ∈ W := by
    rw [hW, mem_sdiff]
    exact ⟨mem_union_left _ (c.isMin.2.1 v c.v_mem), by simp [ne_of_mem h₁ hv, hM₁]⟩
  have hWn : W ∉ ((comps S M₁ M₂).erase (orb a x y)).erase T := by
    intro e
    obtain ⟨_, e⟩ := mem_erase.1 e
    obtain ⟨e1, e2⟩ := mem_erase.1 e
    exact e1 ((mem_comps.1 e2).2.eq c.isMin hM₁W (c.isMin.2.1 v c.v_mem))
  have hcomps : comps (S \ {v, u}) (del M₁ v u) (del M₂ v u) =
      insert W (((comps S M₁ M₂).erase (orb a x y)).erase T) := by
    refine comps_eq (fun R hR => ?_) (fun z hz => ?_)
    · rcases mem_insert.1 hR with rfl | hR
      · exact ⟨sdiff_subset_sdiff (union_subset hOS hTS) (Subset.refl _), hWmin⟩
      · obtain ⟨e1, e⟩ := mem_erase.1 hR
        obtain ⟨e2, e3⟩ := mem_erase.1 e
        obtain ⟨e4, e5⟩ := mem_comps.1 e3
        have hvR : v ∉ R := fun e => e2 (e5.eq c.isMin e c.v_mem)
        have huR : u ∉ R := fun e => e1 (e5.eq hTm e huT)
        refine ⟨fun z hz => mem_sdiff.2 ⟨e4 hz, ?_⟩, min_other h₁ h₂ hv hu hvu hM₁ hM₂ e5 hvR huR⟩
        rw [mem_insert, mem_singleton]
        rintro (rfl | rfl)
        exacts [hvR hz, huR hz]
    · obtain ⟨hzS, hz'⟩ := mem_sdiff.1 hz
      obtain ⟨R, hR, hzR⟩ := exists_comp h₁ h₂ hzS
      by_cases e : R = orb a x y
      · subst e; exact ⟨W, mem_insert_self _ _, mem_sdiff.2 ⟨mem_union_left _ hzR, hz'⟩⟩
      by_cases e' : R = T
      · subst e'; exact ⟨W, mem_insert_self _ _, mem_sdiff.2 ⟨mem_union_right _ hzR, hz'⟩⟩
      exact ⟨R, mem_insert_of_mem (mem_erase.2 ⟨e', mem_erase.2 ⟨e, hR⟩⟩), hzR⟩
  have hWc : W.card / 2 = a + T.card / 2 - 1 := by
    have hsub : ({v, u} : Finset α) ⊆ orb a x y ∪ T := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [mem_union_left _ c.v_mem, mem_union_right _ huT]
    rw [hW, card_sdiff_of_subset hsub, card_union_of_disjoint hdisj, card_pair hvu, c.card_orb, ht]
    omega
  unfold typ rho
  rw [hcomps, insert_val_of_notMem hWn, Multiset.map_cons, hWc, erase_val (s := (comps S M₁ M₂).erase (orb a x y)),
    Multiset.map_erase_of_mem _ _ hT]

/-- `u = x i`: the component of `v` loses two points. -/
theorem typ_even (c : Coord M₁ M₂ v a x y) (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S) {i : ℕ} (hi : 1 ≤ i)
    (hia : i < a) : typ (S \ {v, x i}) (del M₁ v (x i)) (del M₂ v (x i)) =
      (a - 1) ::ₘ rho S M₁ M₂ (orb a x y) := by
  have hOc := c.mem_comps h₁ h₂ hv
  have hOS := c.sub h₁ h₂ hv
  have huO : x i ∈ orb a x y := c.mem_orb.2 (Or.inl ⟨i, hia, rfl⟩)
  obtain ⟨u, hu'⟩ : ∃ u, u = x i := ⟨_, rfl⟩
  rw [← hu'] at huO ⊢
  have hu : u ∈ S := hOS huO
  have hvu : v ≠ u := by
    intro e; have := c.inj 0 c.pos i hia (by rw [c.x0, e, hu']); omega
  have hM₁ : M₁ v ≠ u := by rw [c.m1v, hu']; exact (c.ne _ _).symm
  have hM₂ : M₂ v ≠ u := by rw [c.m2v, hu']; exact (c.ne _ _).symm
  set W := orb a x y \ {v, u} with hW
  have hWmin : IsMin (del M₁ v u) (del M₂ v u) W := by
    refine min_del h₁ h₂ hv hu hvu hM₁ hM₂ c.isMin.2.1 c.isMin.2.2.1 c.v_mem huO ?_ ?_ ?_
    · intro R hR hne c1 c2
      left; rw [c.isMin.2.2.2 R hR hne c1 c2]; exact c.v_mem
    · intro R hR c1 c2 hvR _
      exact c.isMin.2.2.2 R hR ⟨v, hvR⟩ c1 c2
    · intro R _ c1 c2 h0
      have := c.path h₁ h₂ hv hu hvu hM₁ hM₂ c1 c2 h0 (m := i - 1) (by omega)
        (fun l _ hl e => by have := c.inj l (by omega) i hia (by rw [e, hu']); omega)
        (fun l _ _ e => c.ne i l (by rw [e, hu'])) (i - 1) le_rfl
      have e : y (i - 1) = M₂ u := by
        have := c.m2' (i - 1)
        rw [Nat.sub_add_cancel hi] at this
        rw [hu', this]
      rw [e] at this
      have := c2 _ this
      rwa [del_u h₂ hv hu hvu hM₂] at this
  have hWn : W ∉ (comps S M₁ M₂).erase (orb a x y) := by
    intro e
    obtain ⟨e1, e2⟩ := mem_erase.1 e
    obtain ⟨z, hz⟩ := hWmin.1
    exact e1 ((mem_comps.1 e2).2.eq c.isMin hz (mem_sdiff.1 hz).1)
  have hcomps : comps (S \ {v, u}) (del M₁ v u) (del M₂ v u) = insert W ((comps S M₁ M₂).erase (orb a x y)) := by
    refine comps_eq (fun R hR => ?_) (fun z hz => ?_)
    · rcases mem_insert.1 hR with rfl | hR
      · exact ⟨sdiff_subset_sdiff hOS (Subset.refl _), hWmin⟩
      · obtain ⟨e2, e3⟩ := mem_erase.1 hR
        obtain ⟨e4, e5⟩ := mem_comps.1 e3
        have hvR : v ∉ R := fun e => e2 (e5.eq c.isMin e c.v_mem)
        have huR : u ∉ R := fun e => e2 (e5.eq c.isMin e huO)
        refine ⟨fun z hz => mem_sdiff.2 ⟨e4 hz, ?_⟩, min_other h₁ h₂ hv hu hvu hM₁ hM₂ e5 hvR huR⟩
        rw [mem_insert, mem_singleton]
        rintro (rfl | rfl)
        exacts [hvR hz, huR hz]
    · obtain ⟨hzS, hz'⟩ := mem_sdiff.1 hz
      obtain ⟨R, hR, hzR⟩ := exists_comp h₁ h₂ hzS
      by_cases e : R = orb a x y
      · subst e; exact ⟨W, mem_insert_self _ _, mem_sdiff.2 ⟨hzR, hz'⟩⟩
      exact ⟨R, mem_insert_of_mem (mem_erase.2 ⟨e, hR⟩), hzR⟩
  have hWc : W.card / 2 = a - 1 := by
    have hsub : ({v, u} : Finset α) ⊆ orb a x y := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [c.v_mem, huO]
    rw [hW, card_sdiff_of_subset hsub, card_pair hvu, c.card_orb]
    omega
  unfold typ rho
  rw [hcomps, insert_val_of_notMem hWn, Multiset.map_cons, hWc]

/-- `u = y i`, `u` is neither `M₁ v` nor `M₂ v`: the component of `v` is cut into two. -/
theorem typ_odd (c : Coord M₁ M₂ v a x y) (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S) {i : ℕ} (hi : 1 ≤ i)
    (hia : i + 1 < a) : typ (S \ {v, y i}) (del M₁ v (y i)) (del M₂ v (y i)) =
      i ::ₘ (a - 1 - i) ::ₘ rho S M₁ M₂ (orb a x y) := by
  have hOc := c.mem_comps h₁ h₂ hv
  have hOS := c.sub h₁ h₂ hv
  have huO : y i ∈ orb a x y := c.mem_orb.2 (Or.inr ⟨i, by omega, rfl⟩)
  obtain ⟨u, hu'⟩ : ∃ u, u = y i := ⟨_, rfl⟩
  rw [← hu'] at huO ⊢
  have hu : u ∈ S := hOS huO
  have hvu : v ≠ u := by rw [← c.x0, hu']; exact c.ne _ _
  have hM₁ : M₁ v ≠ u := by
    rw [c.m1v, hu']; intro e; have := c.yinj c.pos (by omega) e; omega
  have hM₂ : M₂ v ≠ u := by
    rw [c.m2v, hu']; intro e; have := c.yinj (by omega) (by omega) e; omega
  have hD₁ := del_mem h₁ hv hu hvu hM₁
  have hD₂ := del_mem h₂ hv hu hvu hM₂
  have hM₁u : M₁ u = x i := by rw [hu', c.m1']
  have hM₂u : M₂ u = x (i + 1) := by rw [hu', c.m2]
  set A := (Ico 1 (i + 1)).image x ∪ (range i).image y with hA
  have memA : ∀ z, z ∈ A ↔ (∃ l, (1 ≤ l ∧ l < i + 1) ∧ x l = z) ∨ ∃ l < i, y l = z := by
    intro z; simp [hA]
  set W := orb a x y \ {v, u} with hW
  have hvA : v ∉ A := by
    rw [memA]
    rintro (⟨l, hl, e⟩ | ⟨l, hl, e⟩)
    · have := c.inj l (by omega) 0 c.pos (by rw [e, c.x0]); omega
    · exact c.ne 0 l (by rw [c.x0, e])
  have huA : u ∉ A := by
    rw [memA]
    rintro (⟨l, hl, e⟩ | ⟨l, hl, e⟩)
    · exact c.ne l i (by rw [e, hu'])
    · have := c.yinj (by omega) (by omega) (e.trans hu'); omega
  have hAO : A ⊆ orb a x y := by
    intro z hz
    rw [c.mem_orb]
    rcases (memA z).1 hz with ⟨l, hl, e⟩ | ⟨l, hl, e⟩
    · exact Or.inl ⟨l, by omega, e⟩
    · exact Or.inr ⟨l, by omega, e⟩
  have hAW : A ⊆ W := by
    intro z hz
    rw [hW, mem_sdiff, mem_insert, mem_singleton]
    refine ⟨hAO hz, ?_⟩
    rintro (rfl | rfl)
    exacts [hvA hz, huA hz]
  have hM₂A : M₂ v ∉ A := by
    rw [memA, c.m2v]
    rintro (⟨l, hl, e⟩ | ⟨l, hl, e⟩)
    · exact c.ne _ _ e
    · have := c.yinj (by omega) (by omega) e; omega
  have hM₂uA : M₂ u ∉ A := by
    rw [memA, hM₂u]
    rintro (⟨l, hl, e⟩ | ⟨l, hl, e⟩)
    · have := c.inj l (by omega) (i + 1) hia e; omega
    · exact c.ne _ _ e.symm
  have hM₁A : M₁ v ∈ A := by rw [memA, c.m1v]; exact Or.inr ⟨0, by omega, rfl⟩
  have d₁ : Cl (del M₁ v u) A := by
    intro z hz
    have hzv : z ≠ v := fun e => hvA (e ▸ hz)
    have hzu : z ≠ u := fun e => huA (e ▸ hz)
    by_cases e1 : z = M₁ v
    · rw [e1, del_v h₁ hv hu hvu hM₁, hM₁u, memA]; exact Or.inl ⟨i, by omega, rfl⟩
    by_cases e2 : z = M₁ u
    · rw [e2, del_u h₁ hv hu hvu hM₁]; exact hM₁A
    rw [del_of h₁ hv hu hvu hM₁ hzv hzu e1 e2]
    rcases (memA z).1 hz with ⟨l, hl, e⟩ | ⟨l, hl, e⟩
    · rw [← e, c.m1, memA]
      refine Or.inr ⟨l, ?_, rfl⟩
      have : l ≠ i := by rintro rfl; exact e2 (by rw [hM₁u, e])
      omega
    · rw [← e, c.m1', memA]
      refine Or.inl ⟨l, ⟨?_, by omega⟩, rfl⟩
      have : l ≠ 0 := by rintro rfl; exact e1 (by rw [c.m1v, e])
      omega
  have d₂ : Cl (del M₂ v u) A := by
    intro z hz
    have hzv : z ≠ v := fun e => hvA (e ▸ hz)
    have hzu : z ≠ u := fun e => huA (e ▸ hz)
    rw [del_of h₂ hv hu hvu hM₂ hzv hzu (fun e => hM₂A (e ▸ hz)) (fun e => hM₂uA (e ▸ hz))]
    rcases (memA z).1 hz with ⟨l, hl, e⟩ | ⟨l, hl, e⟩
    · have : l = l - 1 + 1 := by omega
      rw [← e, this, c.m2', memA]
      exact Or.inr ⟨l - 1, by omega, rfl⟩
    · rw [← e, c.m2, memA]; exact Or.inl ⟨l + 1, by omega, rfl⟩
  have w₁ := cl_del h₁ hv hu hvu hM₁ c.isMin.2.1 c.v_mem huO
  have w₂ := cl_del h₂ hv hu hvu hM₂ c.isMin.2.2.1 c.v_mem huO
  -- a stable part which contains neither `M₁ v` nor `M₂ v` is empty
  have avoid : ∀ R ⊆ W, Cl (del M₁ v u) R → Cl (del M₂ v u) R → M₁ v ∉ R → M₂ v ∉ R → ¬R.Nonempty := by
    intro R hR c1 c2 a1 a2 hne
    have hvR : v ∉ R := fun e => by have := hR e; simp [hW] at this
    have huR : u ∉ R := fun e => by have := hR e; simp [hW] at this
    have := c.isMin.2.2.2 R (hR.trans sdiff_subset) hne (cl_of_out h₁ hv hu hvu hM₁ c1 hvR huR a1)
      (cl_of_out h₂ hv hu hvu hM₂ c2 hvR huR a2)
    exact hvR (this ▸ c.v_mem)
  have hAmin : IsMin (del M₁ v u) (del M₂ v u) A := by
    refine ⟨⟨_, hM₁A⟩, d₁, d₂, fun R hR hne c1 c2 => ?_⟩
    have hR2 : M₂ v ∉ R := fun e => hM₂A (hR e)
    have hR1 : M₁ v ∈ R := by
      by_contra e; exact avoid R (hR.trans hAW) c1 c2 e hR2 hne
    have := avoid (A \ R) (sdiff_subset.trans hAW) (d₁.sdiff hD₁ c1) (d₂.sdiff hD₂ c2)
      (fun e => (mem_sdiff.1 e).2 hR1) (fun e => hM₂A (mem_sdiff.1 e).1)
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at this
    exact Subset.antisymm hR this
  have hM₂W : M₂ v ∈ W \ A := by
    rw [mem_sdiff, hW, mem_sdiff]
    exact ⟨⟨c.isMin.2.2.1 v c.v_mem, by simp [ne_of_mem h₂ hv, hM₂]⟩, hM₂A⟩
  have hBmin : IsMin (del M₁ v u) (del M₂ v u) (W \ A) := by
    have b₁ := w₁.sdiff hD₁ d₁
    have b₂ := w₂.sdiff hD₂ d₂
    refine ⟨⟨_, hM₂W⟩, b₁, b₂, fun R hR hne c1 c2 => ?_⟩
    have hR1 : M₁ v ∉ R := fun e => (mem_sdiff.1 (hR e)).2 hM₁A
    have hR2 : M₂ v ∈ R := by
      by_contra e; exact avoid R (hR.trans sdiff_subset) c1 c2 hR1 e hne
    have := avoid ((W \ A) \ R) (sdiff_subset.trans sdiff_subset) (b₁.sdiff hD₁ c1) (b₂.sdiff hD₂ c2)
      (fun e => (mem_sdiff.1 (mem_sdiff.1 e).1).2 hM₁A) (fun e => (mem_sdiff.1 e).2 hR2)
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at this
    exact Subset.antisymm hR this
  have hBn : W \ A ∉ (comps S M₁ M₂).erase (orb a x y) := by
    intro e
    obtain ⟨e1, e2⟩ := mem_erase.1 e
    exact e1 ((mem_comps.1 e2).2.eq c.isMin hM₂W (c.isMin.2.2.1 v c.v_mem))
  have hAn : A ∉ insert (W \ A) ((comps S M₁ M₂).erase (orb a x y)) := by
    intro e
    rcases mem_insert.1 e with e | e
    · rw [e] at hM₁A; exact (mem_sdiff.1 hM₁A).2 (e ▸ hM₁A)
    · obtain ⟨e1, e2⟩ := mem_erase.1 e
      exact e1 ((mem_comps.1 e2).2.eq c.isMin hM₁A (c.isMin.2.1 v c.v_mem))
  have hWS : W ⊆ S \ {v, u} := sdiff_subset_sdiff hOS (Subset.refl _)
  have hcomps : comps (S \ {v, u}) (del M₁ v u) (del M₂ v u) =
      insert A (insert (W \ A) ((comps S M₁ M₂).erase (orb a x y))) := by
    refine comps_eq (fun R hR => ?_) (fun z hz => ?_)
    · rcases mem_insert.1 hR with rfl | hR
      · exact ⟨hAW.trans hWS, hAmin⟩
      rcases mem_insert.1 hR with rfl | hR
      · exact ⟨sdiff_subset.trans hWS, hBmin⟩
      · obtain ⟨e2, e3⟩ := mem_erase.1 hR
        obtain ⟨e4, e5⟩ := mem_comps.1 e3
        have hvR : v ∉ R := fun e => e2 (e5.eq c.isMin e c.v_mem)
        have huR : u ∉ R := fun e => e2 (e5.eq c.isMin e huO)
        refine ⟨fun z hz => mem_sdiff.2 ⟨e4 hz, ?_⟩, min_other h₁ h₂ hv hu hvu hM₁ hM₂ e5 hvR huR⟩
        rw [mem_insert, mem_singleton]
        rintro (rfl | rfl)
        exacts [hvR hz, huR hz]
    · obtain ⟨hzS, hz'⟩ := mem_sdiff.1 hz
      obtain ⟨R, hR, hzR⟩ := exists_comp h₁ h₂ hzS
      by_cases e : R = orb a x y
      · subst e
        by_cases hzA : z ∈ A
        · exact ⟨A, mem_insert_self _ _, hzA⟩
        · exact ⟨W \ A, mem_insert_of_mem (mem_insert_self _ _), mem_sdiff.2 ⟨mem_sdiff.2 ⟨hzR, hz'⟩, hzA⟩⟩
      exact ⟨R, mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨e, hR⟩)), hzR⟩
  have hWc : W.card = 2 * a - 2 := by
    have hsub : ({v, u} : Finset α) ⊆ orb a x y := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [c.v_mem, huO]
    rw [hW, card_sdiff_of_subset hsub, card_pair hvu, c.card_orb]
  have hAc : A.card = 2 * i := by
    rw [hA, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, card_range, Nat.card_Ico]
    · omega
    · intro l hl m hm e
      have h1 := mem_range.1 (mem_coe.1 hl); have h2 := mem_range.1 (mem_coe.1 hm)
      exact c.yinj (by omega) (by omega) e
    · intro l hl m hm e
      have h1 := mem_Ico.1 (mem_coe.1 hl); have h2 := mem_Ico.1 (mem_coe.1 hm)
      exact c.inj l (by omega) m (by omega) e
    · rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨l, _, rfl⟩ := mem_image.1 hz
      obtain ⟨m, _, e⟩ := mem_image.1 hz'
      exact c.ne l m e.symm
  have hBc : (W \ A).card = 2 * (a - 1 - i) := by
    rw [card_sdiff_of_subset hAW, hWc, hAc]; omega
  unfold typ rho
  rw [hcomps, insert_val_of_notMem hAn, insert_val_of_notMem hBn, Multiset.map_cons, Multiset.map_cons, hAc, hBc,
    Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]

/-- The sum over the choices of `u`. -/
theorem sum_children (c : Coord M₁ M₂ v a x y) (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S)
    (f : Multiset ℕ → ℝ) :
    ∑ u ∈ S \ {v, M₁ v, M₂ v}, f (typ (S \ {v, u}) (del M₁ v u) (del M₂ v u)) =
      ((rho S M₁ M₂ (orb a x y)).map fun t : ℕ =>
          2 * (t : ℝ) * f ((a + t - 1) ::ₘ (rho S M₁ M₂ (orb a x y)).erase t)).sum +
        ((a : ℝ) - 1) * f ((a - 1) ::ₘ rho S M₁ M₂ (orb a x y)) +
        ∑ i ∈ Ico 1 (a - 1), f (i ::ₘ (a - 1 - i) ::ₘ rho S M₁ M₂ (orb a x y)) := by
  set F : α → ℝ := fun u => f (typ (S \ {v, u}) (del M₁ v u) (del M₂ v u)) with hF
  have hOS := c.sub h₁ h₂ hv
  have hp := c.pos
  have hset : S \ {v, M₁ v, M₂ v} = ((comps S M₁ M₂).erase (orb a x y)).biUnion id ∪
      ((Ico 1 a).image x ∪ (Ico 1 (a - 1)).image y) := by
    ext z
    rw [mem_sdiff, mem_union, mem_biUnion, mem_union, mem_insert, mem_insert, mem_singleton, mem_image, mem_image]
    constructor
    · rintro ⟨hz, hz'⟩
      obtain ⟨R, hR, hzR⟩ := exists_comp h₁ h₂ hz
      by_cases e : R = orb a x y
      · right
        subst e
        rcases c.mem_orb.1 hzR with ⟨l, hl, e⟩ | ⟨l, hl, e⟩
        · left
          refine ⟨l, mem_Ico.2 ⟨?_, hl⟩, e⟩
          rcases Nat.eq_zero_or_pos l with rfl | h
          · exact absurd (Or.inl (by rw [← e, c.x0])) hz'
          · exact h
        · right
          refine ⟨l, mem_Ico.2 ⟨?_, ?_⟩, e⟩
          · rcases Nat.eq_zero_or_pos l with rfl | h
            · exact absurd (Or.inr (Or.inl (by rw [← e, c.m1v]))) hz'
            · exact h
          · by_contra h
            have : l = a - 1 := by omega
            subst this
            exact hz' (Or.inr (Or.inr (by rw [← e, c.m2v])))
      · exact Or.inl ⟨R, mem_erase.2 ⟨e, hR⟩, hzR⟩
    · rintro (⟨R, hR, hzR⟩ | ⟨l, hl, e⟩ | ⟨l, hl, e⟩)
      · obtain ⟨e1, e2⟩ := mem_erase.1 hR
        obtain ⟨e3, e4⟩ := mem_comps.1 e2
        have hn : ∀ w ∈ orb a x y, z ≠ w := fun w hw e => e1 (e4.eq c.isMin hzR (e ▸ hw))
        refine ⟨e3 hzR, ?_⟩
        rintro (e | e | e)
        exacts [hn _ c.v_mem e, hn _ (c.isMin.2.1 v c.v_mem) e, hn _ (c.isMin.2.2.1 v c.v_mem) e]
      · rw [mem_Ico] at hl
        subst e
        refine ⟨hOS (c.mem_orb.2 (Or.inl ⟨l, hl.2, rfl⟩)), ?_⟩
        rintro (e | e | e)
        · have := c.inj l hl.2 0 hp (by rw [e, c.x0]); omega
        · rw [c.m1v] at e; exact c.ne _ _ e
        · rw [c.m2v] at e; exact c.ne _ _ e
      · rw [mem_Ico] at hl
        subst e
        refine ⟨hOS (c.mem_orb.2 (Or.inr ⟨l, by omega, rfl⟩)), ?_⟩
        rintro (e | e | e)
        · rw [← c.x0] at e; exact c.ne _ _ e.symm
        · rw [c.m1v] at e; have := c.yinj (by omega) (by omega) e; omega
        · rw [c.m2v] at e; have := c.yinj (by omega) (by omega) e; omega
  have hd1 : Disjoint (((comps S M₁ M₂).erase (orb a x y)).biUnion id)
      ((Ico 1 a).image x ∪ (Ico 1 (a - 1)).image y) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨R, hR, hzR⟩ := mem_biUnion.1 hz
    obtain ⟨e1, e2⟩ := mem_erase.1 hR
    refine e1 ((mem_comps.1 e2).2.eq c.isMin hzR (c.mem_orb.2 ?_))
    rcases mem_union.1 hz' with h | h
    · obtain ⟨l, hl, e⟩ := mem_image.1 h
      exact Or.inl ⟨l, (mem_Ico.1 hl).2, e⟩
    · obtain ⟨l, hl, e⟩ := mem_image.1 h
      have := (mem_Ico.1 hl).2
      exact Or.inr ⟨l, by omega, e⟩
  have hd2 : Disjoint ((Ico 1 a).image x) ((Ico 1 (a - 1)).image y) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨l, _, rfl⟩ := mem_image.1 hz
    obtain ⟨m, _, e⟩ := mem_image.1 hz'
    exact c.ne l m e.symm
  have hd3 : (((comps S M₁ M₂).erase (orb a x y) : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
    intro R hR R' hR' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    exact hne ((mem_comps.1 (mem_erase.1 hR).2).2.eq (mem_comps.1 (mem_erase.1 hR').2).2 hz hz')
  rw [hset, sum_union hd1, sum_union hd2, sum_biUnion hd3, add_assoc]
  congr 1
  · have h : ∀ R ∈ (comps S M₁ M₂).erase (orb a x y), ∑ u ∈ id R, F u = 2 * ((R.card / 2 : ℕ) : ℝ) *
        f ((a + R.card / 2 - 1) ::ₘ (rho S M₁ M₂ (orb a x y)).erase (R.card / 2)) := by
      intro R hR
      refine (sum_congr rfl fun u hu => congrArg f (typ_merge c h₁ h₂ hv hR hu)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      obtain ⟨t, _, ht⟩ := comp_card h₁ h₂ (mem_erase.1 hR).2
      congr 1
      rw [ht, Nat.mul_div_cancel_left _ (by norm_num)]
      push_cast; ring
    rw [sum_congr rfl h]
    conv_rhs => rw [rho, Multiset.map_map]
    rfl
  · congr 1
    · rw [sum_image fun l hl m hm e => c.inj l (mem_Ico.1 hl).2 m (mem_Ico.1 hm).2 e,
        sum_congr rfl fun l hl => congrArg f (typ_even c h₁ h₂ hv (mem_Ico.1 hl).1 (mem_Ico.1 hl).2), sum_const,
        nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hp, Nat.cast_one]
    · rw [sum_image fun l hl m hm e => c.yinj (by have := (mem_Ico.1 hl).2; omega) (by have := (mem_Ico.1 hm).2; omega) e]
      exact sum_congr rfl fun l hl => congrArg f (typ_odd c h₁ h₂ hv (mem_Ico.1 hl).1
        (by have := (mem_Ico.1 hl).2; omega))

end

end HamiltonDecompositions.LH
