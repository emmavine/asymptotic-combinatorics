module

public import Groups.Steps

/-!
# Lists of rectangles on a union of blocks of columns

`blockLists`: the columns are `K × X`, and the result `RectLists` is applied to each block `{k} × X`. It is used for the three kinds
of names, and for the digits. A block without sign gets the empty list.
-/

@[expose] public section

namespace Groups.Labels

open Finset

section Emb

variable {J K X : Type} [DecidableEq J] [DecidableEq K] [DecidableEq X]

/-- A rectangle in the block `k`. -/
def emb (k : K) (r : Rect J X) : Rect J (K × X) := ((r.1.1, (k, r.1.2)), (r.2.1, (k, r.2.2)))

theorem emb_inj (k : K) : Function.Injective (emb (J := J) (X := X) k) := by
  rintro ⟨⟨i, x⟩, j, y⟩ ⟨⟨i', x'⟩, j', y'⟩ e
  simp only [emb, Prod.mk.injEq, true_and] at e ⊢
  exact e

theorem emb_pos (k k' : K) (r : Rect J X) (i : J) (x : X) : (emb k r).Pos (i, (k', x)) ↔ k' = k ∧ r.Pos (i, x) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := r
  simp only [emb, Rect.Pos, Prod.mk.injEq]; tauto

theorem emb_neg (k k' : K) (r : Rect J X) (i : J) (x : X) : (emb k r).Neg (i, (k', x)) ↔ k' = k ∧ r.Neg (i, x) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := r
  simp only [emb, Rect.Neg, Prod.mk.injEq]; tauto

theorem emb_rows (k : K) (r : Rect J X) (i j : J) : (emb k r).Rows i j ↔ r.Rows i j := Iff.rfl

theorem emb_ent (k k' : K) (r : Rect J X) (i : J) (x : X) :
    (emb k r).ent (i, (k', x)) = if k' = k then r.ent (i, x) else 0 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := r
  unfold emb Rect.ent
  by_cases h : k' = k
  · simp [h]
  · simp [h]

variable [Fintype K] (L : K → Finset (Rect J X))

/-- The union of the lists of the blocks. -/
def union : Finset (Rect J (K × X)) := univ.biUnion fun k => (L k).image (emb k)

theorem mem_union' {r : Rect J (K × X)} : r ∈ union L ↔ ∃ k, ∃ r' ∈ L k, emb k r' = r := by simp [union]

theorem filter_le (k : K) (P : Rect J (K × X) → Prop) (Q : Rect J X → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ k' r, P (emb k' r) → k' = k ∧ Q r) : ((union L).filter P).card ≤ ((L k).filter Q).card := by
  refine le_trans (card_le_card fun r hr => ?_) (card_image_le (f := emb k))
  obtain ⟨m, p⟩ := mem_filter.1 hr
  obtain ⟨k', r', hr', rfl⟩ := (mem_union' L).1 m
  obtain ⟨rfl, q⟩ := h k' r' p
  exact mem_image_of_mem _ (mem_filter.2 ⟨hr', q⟩)

theorem uses_union (k : K) (i : J) (x : X) : uses (union L) (i, (k, x)) ≤ uses (L k) (i, x) := by
  refine filter_le L k _ _ fun k' r h => ?_
  rw [emb_pos, emb_neg] at h
  rcases h with ⟨e, h⟩ | ⟨e, h⟩
  exacts [⟨e.symm, Or.inl h⟩, ⟨e.symm, Or.inr h⟩]

theorem sum_union' (F : Rect J (K × X) → ℤ) : ∑ r ∈ union L, F r = ∑ k, ∑ r ∈ L k, F (emb k r) := by
  unfold union
  rw [sum_biUnion]
  · exact sum_congr rfl fun k _ => sum_image fun r _ r' _ e => emb_inj k e
  · intro k _ k' _ ne
    refine disjoint_left.2 fun r h h' => ne ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 h
    obtain ⟨b, -, e⟩ := mem_image.1 h'
    exact (congrArg (fun r : Rect J (K × X) => r.1.2.1) e).symm

theorem clean_union (h : ∀ k, Clean (L k)) : Clean (union L) := by
  rintro ⟨i, k, x⟩
  constructor
  · refine le_trans (filter_le L k _ (fun r => r.Pos (i, x)) fun k' r h => ?_) (h k (i, x)).1
    rw [emb_pos] at h; exact ⟨h.1.symm, h.2⟩
  · refine le_trans (filter_le L k _ (fun r => r.Neg (i, x)) fun k' r h => ?_) (h k (i, x)).2
    rw [emb_neg] at h; exact ⟨h.1.symm, h.2⟩

end Emb

theorem gen_empty {J X : Type} [DecidableEq J] [DecidableEq X] {D : J × X → ℤ} (h : ∀ p, D p = 0) : Gen ∅ D :=
  ⟨∅, subset_rfl, fun p => by simp, fun p => by rw [sum_empty, h p]⟩

/-- The properties of a list on `J × (K × X)`, with bounds `C` for the multiplicity and `m` for the used places of a block. -/
structure BlockList {J K X : Type} [Fintype J] [Fintype K] [Fintype X] [DecidableEq J] [DecidableEq K] [DecidableEq X]
    (sg : J × (K × X) → ℤ) (Φ : Finset (J × (K × X))) (C m : ℝ) (l : Finset (Rect J (K × X))) : Prop where
  ok : ∀ r ∈ l, r.Ok
  same : ∀ r ∈ l, r.1.2.1 = r.2.2.1
  block : ∀ r ∈ l, ∃ i x, sg (i, (r.1.2.1, x)) ≠ 0
  gen : ∀ D, Carried sg D → (∀ i k, ∑ x, D (i, (k, x)) = 0) → (∀ v, ∑ i, D (i, v) = 0) → Gen l D
  sign : ∀ r ∈ l, ∀ p, (r.Pos p → sg p ≠ -1 ∧ p ∉ Φ) ∧ (r.Neg p → sg p ≠ 1 ∧ p ∉ Φ)
  uses : ∀ p, (uses l p : ℝ) ≤ C
  partner : ∀ p j, (l.filter fun r => r.Pos p ∧ r.Rows p.1 j).card ≤ 1 ∧ (l.filter fun r => r.Neg p ∧ r.Rows p.1 j).card ≤ 1
  row : ∀ i k, ((univ.filter fun x => 0 < Groups.uses l (i, (k, x))).card : ℝ) ≤ m
  col : ∀ v, ((univ.filter fun i => 0 < Groups.uses l (i, v)).card : ℝ) ≤ m

theorem blockLists (RL : RectLists) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ,
    ∀ (J K X : Type) [Fintype J] [Fintype K] [Fintype X] [DecidableEq J] [DecidableEq K] [DecidableEq X]
      (sg : J × (K × X) → ℤ) (Φ : Finset (J × (K × X))), n₀ ≤ Fintype.card J → Fintype.card X ≤ Fintype.card J →
      (Fintype.card J : ℝ) ≤ Fintype.card X * Real.log (Fintype.card J) ^ 2 →
      (∀ k, Signs (fun p : J × X => sg (p.1, (k, p.2))) ((Fintype.card J : ℝ) ^ (1 - α))) →
      (∀ k, Forbidden (fun p : J × X => sg (p.1, (k, p.2))) (univ.filter fun p : J × X => (p.1, (k, p.2)) ∈ Φ)
        ((Fintype.card J : ℝ) ^ (1 - α))) →
      ∃ l, BlockList sg Φ C (C * Lr α (Fintype.card J)) l := by
  classical
  obtain ⟨C, n₀, H⟩ := RL α h0 h1
  refine ⟨|C|, abs_nonneg C, n₀, ?_⟩
  intro J K X _ _ _ _ _ _ sg Φ hn hX hX' hs hf
  have L0 : 0 ≤ Lr α (Fintype.card J) := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  have le : C * Lr α (Fintype.card J) ≤ |C| * Lr α (Fintype.card J) := mul_le_mul_of_nonneg_right (le_abs_self C) L0
  -- one block
  have one : ∀ k, ∃ l : Finset (Rect J X), (∀ r ∈ l, r.Ok) ∧ (l.Nonempty → ∃ i x, sg (i, (k, x)) ≠ 0) ∧
      (∀ D, Carried (fun p : J × X => sg (p.1, (k, p.2))) D → ZeroMargins D → Gen l D) ∧
      (∀ r ∈ l, ∀ i x, (r.Pos (i, x) → sg (i, (k, x)) ≠ -1 ∧ (i, (k, x)) ∉ Φ) ∧
        (r.Neg (i, x) → sg (i, (k, x)) ≠ 1 ∧ (i, (k, x)) ∉ Φ)) ∧
      (∀ p, (uses l p : ℝ) ≤ |C|) ∧
      (∀ p j, (l.filter fun r => r.Pos p ∧ r.Rows p.1 j).card ≤ 1 ∧ (l.filter fun r => r.Neg p ∧ r.Rows p.1 j).card ≤ 1) ∧
      (∀ i, ((univ.filter fun x => 0 < uses l (i, x)).card : ℝ) ≤ |C| * Lr α (Fintype.card J)) ∧
      ∀ x, ((univ.filter fun i => 0 < uses l (i, x)).card : ℝ) ≤ |C| * Lr α (Fintype.card J) := by
    intro k
    by_cases e : ∃ i x, sg (i, (k, x)) ≠ 0
    · obtain ⟨l, h1, h2, h3, h4, h5, h6, h7⟩ := H J X (fun p => sg (p.1, (k, p.2)))
        (univ.filter fun p : J × X => (p.1, (k, p.2)) ∈ Φ) hn hX hX' (hs k) (hf k)
      refine ⟨l, h1, fun _ => e, h2, fun r hr i x => ?_, fun p => (h4 p).trans (le_abs_self C), h5,
        fun i => (h6 i).trans le, fun x => (h7 x).trans le⟩
      have := h3 r hr (i, x)
      simpa using this
    · push Not at e
      refine ⟨∅, by simp, by simp, fun D hD _ => gen_empty fun p => ?_, by simp, fun p => ?_, by simp, fun i => ?_, fun x => ?_⟩
      · rcases hD p with h | h
        · exact h
        · rw [h]; exact e _ _
      · simp [uses]
      · simpa [uses] using mul_nonneg (abs_nonneg C) L0
      · simpa [uses] using mul_nonneg (abs_nonneg C) L0
  choose L ok ne gen sign use part row col using one
  refine ⟨union L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨k, r', hr', rfl⟩ := (mem_union' L).1 hr
    exact ⟨(ok k r' hr').1, fun e => (ok k r' hr').2 (congrArg (fun p : K × X => p.2) e)⟩
  · intro r hr
    obtain ⟨k, r', hr', rfl⟩ := (mem_union' L).1 hr
    rfl
  · intro r hr
    obtain ⟨k, r', hr', rfl⟩ := (mem_union' L).1 hr
    exact ne k ⟨r', hr'⟩
  · intro D hD hr hc
    have g : ∀ k, Gen (L k) fun p : J × X => D (p.1, (k, p.2)) := fun k =>
      gen k _ (fun p => hD (p.1, (k, p.2))) ⟨fun i => hr i k, fun x => hc (k, x)⟩
    choose S sub cl sum using g
    refine ⟨union S, fun r hr => ?_, clean_union S cl, ?_⟩
    · obtain ⟨k, r', hr', rfl⟩ := (mem_union' S).1 hr
      exact (mem_union' L).2 ⟨k, r', sub k hr', rfl⟩
    · rintro ⟨i, k, x⟩
      have t := sum k (i, x)
      dsimp only at t
      rw [sum_union', ← t]
      simp only [emb_ent]
      rw [sum_eq_single k]
      · simp
      · intro k' _ ne
        exact sum_eq_zero fun r _ => if_neg (Ne.symm ne)
      · exact fun h => absurd (mem_univ k) h
  · rintro r hr ⟨i, k', x⟩
    obtain ⟨k, r', hr', rfl⟩ := (mem_union' L).1 hr
    rw [emb_pos, emb_neg]
    constructor
    · rintro ⟨rfl, h⟩; exact (sign _ r' hr' i x).1 h
    · rintro ⟨rfl, h⟩; exact (sign _ r' hr' i x).2 h
  · rintro ⟨i, k, x⟩
    exact le_trans (by exact_mod_cast uses_union L k i x) (use k (i, x))
  · rintro ⟨i, k, x⟩ j
    constructor
    · refine le_trans (filter_le L k _ (fun r => r.Pos (i, x) ∧ r.Rows i j) fun k' r h => ?_) (part k (i, x) j).1
      rw [emb_pos] at h; exact ⟨h.1.1.symm, h.1.2, h.2⟩
    · refine le_trans (filter_le L k _ (fun r => r.Neg (i, x) ∧ r.Rows i j) fun k' r h => ?_) (part k (i, x) j).2
      rw [emb_neg] at h; exact ⟨h.1.1.symm, h.1.2, h.2⟩
  · intro i k
    refine le_trans ?_ (row k i)
    exact_mod_cast card_le_card fun x hx =>
      mem_filter.2 ⟨mem_univ _, lt_of_lt_of_le (mem_filter.1 hx).2 (uses_union L k i x)⟩
  · rintro ⟨k, x⟩
    refine le_trans ?_ (col k x)
    exact_mod_cast card_le_card fun i hi =>
      mem_filter.2 ⟨mem_univ _, lt_of_lt_of_le (mem_filter.1 hi).2 (uses_union L k i x)⟩

end Groups.Labels
