module

public import Groups.Defs
public import Groups.Rect.Greedy

/-!
# Images of the formal names, private paths, auxiliary rows

`l` is the list with formal rows `F` and formal columns `Y`. One integer `A` bounds all the numbers of uses. `Data` contains the
choices: images `imR`, `imC` of the rows and columns; for a formal place `f = (a, s)` in use the private column `y f` and the
private row `k f` of the path `im a → y f → k f → im s`; for each rectangle `r` the auxiliary row `jj r`.
-/

@[expose] public section

namespace Groups.RectProof

open Finset

variable {J X F Y : Type} [Fintype J] [Fintype X] [Fintype F] [Fintype Y] [DecidableEq J] [DecidableEq X] [DecidableEq F]
  [DecidableEq Y]

/-! ## Corners -/

section Corners

variable {R K : Type} [DecidableEq R] [DecidableEq K]

/-- The four places of a rectangle. -/
def corners (r : Rect R K) : Finset (R × K) := {r.1, r.2, (r.1.1, r.2.2), (r.2.1, r.1.2)}

lemma mem_corners {r : Rect R K} {p : R × K} : p ∈ corners r ↔ r.Pos p ∨ r.Neg p := by
  unfold corners Rect.Pos Rect.Neg
  simp only [mem_insert, mem_singleton]
  tauto

lemma card_corners (r : Rect R K) : (corners r).card ≤ 4 := card_le_four

lemma corner_row {r : Rect R K} {p : R × K} (h : p ∈ corners r) : p.1 = r.1.1 ∨ p.1 = r.2.1 := by
  unfold corners at h
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

lemma corner_col {r : Rect R K} {p : R × K} (h : p ∈ corners r) : p.2 = r.1.2 ∨ p.2 = r.2.2 := by
  unfold corners at h
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

lemma uses_eq (l : Finset (Rect R K)) (p : R × K) : uses l p = (l.filter fun r => p ∈ corners r).card := by
  unfold uses
  congr 1
  exact filter_congr fun r _ => mem_corners.symm

/-- The places in use. -/
def Used (l : Finset (Rect R K)) : Finset (R × K) := l.biUnion corners

lemma mem_Used {l : Finset (Rect R K)} {p : R × K} : p ∈ Used l ↔ ∃ r ∈ l, p ∈ corners r := mem_biUnion

lemma card_Used (l : Finset (Rect R K)) : (Used l).card ≤ l.card * 4 := card_biUnion_le_card_mul _ _ _ fun r _ => card_corners r

lemma card_Used_row (l : Finset (Rect R K)) (a : R) : ((Used l).filter fun p => p.1 = a).card ≤ rowUses l a * 2 := by
  have h : ((Used l).filter fun p => p.1 = a) ⊆ (l.filter fun r => r.1.1 = a ∨ r.2.1 = a).biUnion fun r =>
      {(a, r.1.2), (a, r.2.2)} := by
    intro p hp
    obtain ⟨h1, rfl⟩ := mem_filter.1 hp
    obtain ⟨r, hr, hc⟩ := mem_Used.1 h1
    refine mem_biUnion.2 ⟨r, mem_filter.2 ⟨hr, ?_⟩, ?_⟩
    · rcases corner_row hc with h | h
      exacts [Or.inl h.symm, Or.inr h.symm]
    · rcases corner_col hc with h | h
      · exact mem_insert.2 (Or.inl (Prod.ext rfl h))
      · exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext rfl h)))
  exact (card_le_card h).trans (card_biUnion_le_card_mul _ _ _ fun r _ => card_le_two)

lemma card_Used_col (l : Finset (Rect R K)) (s : K) : ((Used l).filter fun p => p.2 = s).card ≤ colUses l s * 2 := by
  have h : ((Used l).filter fun p => p.2 = s) ⊆ (l.filter fun r => r.1.2 = s ∨ r.2.2 = s).biUnion fun r =>
      {(r.1.1, s), (r.2.1, s)} := by
    intro p hp
    obtain ⟨h1, rfl⟩ := mem_filter.1 hp
    obtain ⟨r, hr, hc⟩ := mem_Used.1 h1
    refine mem_biUnion.2 ⟨r, mem_filter.2 ⟨hr, ?_⟩, ?_⟩
    · rcases corner_col hc with h | h
      exacts [Or.inl h.symm, Or.inr h.symm]
    · rcases corner_row hc with h | h
      · exact mem_insert.2 (Or.inl (Prod.ext h rfl))
      · exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext h rfl)))
  exact (card_le_card h).trans (card_biUnion_le_card_mul _ _ _ fun r _ => card_le_two)

lemma sum_rowUses [Fintype R] (l : Finset (Rect R K)) : ∑ a, rowUses l a ≤ l.card * 2 := by
  unfold rowUses
  simp only [card_filter]
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun r _ => ?_
  rw [← card_filter]
  refine (card_le_card (t := {r.1.1, r.2.1}) fun a ha => ?_).trans card_le_two
  rcases (mem_filter.1 ha).2 with h | h <;> simp [h]

lemma sum_colUses [Fintype K] (l : Finset (Rect R K)) : ∑ a, colUses l a ≤ l.card * 2 := by
  unfold colUses
  simp only [card_filter]
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun r _ => ?_
  rw [← card_filter]
  refine (card_le_card (t := {r.1.2, r.2.2}) fun a ha => ?_).trans card_le_two
  rcases (mem_filter.1 ha).2 with h | h <;> simp [h]

end Corners

/-! ## The hypotheses and the choices -/

/-- A real place. -/
def IsReal (q : (J ⊕ F) × (X ⊕ Y)) : Prop := q.1.isLeft = true ∧ q.2.isLeft = true

instance (q : (J ⊕ F) × (X ⊕ Y)) : Decidable (IsReal q) := by unfold IsReal; infer_instance

variable (sg : J × X → ℤ) (Φ : Finset (J × X)) (l : Finset (Rect (J ⊕ F) (X ⊕ Y))) (c A : ℕ)

/-- What is known about the list with formal names. -/
structure Input : Prop where
  ok : ∀ r ∈ l, r.Ok
  sign : ∀ r ∈ l, ∀ i x, (r.Pos (.inl i, .inl x) → sg (i, x) = 1) ∧ (r.Neg (.inl i, .inl x) → sg (i, x) = -1)
  uses_le : ∀ p, uses l p ≤ c
  rows : ∀ a, rowUses l a ≤ A
  cols : ∀ s, colUses l s ≤ A
  card : l.card ≤ A * A
  sgr : ∀ i, (univ.filter fun x => sg (i, x) ≠ 0).card ≤ A
  sgc : ∀ x, (univ.filter fun i => sg (i, x) ≠ 0).card ≤ A
  phr : ∀ i, (univ.filter fun x => (i, x) ∈ Φ).card ≤ A
  phc : ∀ x, (univ.filter fun i => (i, x) ∈ Φ).card ≤ A
  out : ∀ p ∈ Φ, sg p = 0
  one : 1 ≤ A
  big : (200 + 40 * c) * A < Fintype.card X
  le : Fintype.card X ≤ Fintype.card J

/-- Neither in the support nor forbidden. -/
def Free (p : J × X) : Prop := sg p = 0 ∧ p ∉ Φ

instance (p : J × X) : Decidable (Free sg Φ p) := by unfold Free; infer_instance

/-- The formal places in use. -/
def FU : Finset ((J ⊕ F) × (X ⊕ Y)) := (Used l).filter fun q => ¬IsReal q

variable {l} in
/-- The columns of the circuit of `r`. -/
def KK (imC : X ⊕ Y → X) (y : (J ⊕ F) × (X ⊕ Y) → X) (r : Rect (J ⊕ F) (X ⊕ Y)) : Finset X :=
  {imC r.1.2, imC r.2.2} ∪ ((corners r).filter fun q => ¬IsReal q).image y

structure Images where
  imR : J ⊕ F → J
  imC : X ⊕ Y → X
  imR_inl : ∀ i, imR (.inl i) = i
  imC_inl : ∀ x, imC (.inl x) = x
  imC_ne : ∀ r ∈ l, imC r.1.2 ≠ imC r.2.2
  loadR : ∀ i, ((Used l).filter fun q => imR q.1 = i).card ≤ 8 * A
  loadC : ∀ x, ((Used l).filter fun q => imC q.2 = x).card ≤ 8 * A
  loadl : ∀ x, (l.filter fun r => imC r.1.2 = x ∨ imC r.2.2 = x).card ≤ 4 * A

structure Data extends Images l A where
  y : (J ⊕ F) × (X ⊕ Y) → X
  k : (J ⊕ F) × (X ⊕ Y) → J
  jj : Rect (J ⊕ F) (X ⊕ Y) → J
  y_free : ∀ f ∈ FU l, Free sg Φ (imR f.1, y f)
  y_col : ∀ r ∈ l, ∀ f ∈ corners r, ¬IsReal f → y f ≠ imC r.1.2 ∧ y f ≠ imC r.2.2
  y_row : ∀ f ∈ FU l, ∀ f' ∈ FU l, f ≠ f' → imR f.1 = imR f'.1 → y f ≠ y f'
  y_rect : ∀ r ∈ l, ∀ f ∈ corners r, ∀ f' ∈ corners r, ¬IsReal f → ¬IsReal f' → f ≠ f' → y f ≠ y f'
  y_load : ∀ x, ((FU l).filter fun f => y f = x).card ≤ 5 * A
  k_free : ∀ f ∈ FU l, Free sg Φ (k f, y f) ∧ Free sg Φ (k f, imC f.2)
  k_im : ∀ f ∈ FU l, ∀ f' ∈ FU l, k f = imR f'.1 → y f ≠ y f' ∧ imC f.2 ≠ y f'
  k_ne : ∀ f ∈ FU l, ∀ f' ∈ FU l, f ≠ f' → k f = k f' → y f ≠ y f' ∧ y f ≠ imC f'.2 ∧ imC f.2 ≠ y f' ∧ imC f.2 ≠ imC f'.2
  k_load : ∀ i, ((FU l).filter fun f => k f = i).card ≤ 5 * A
  j_free : ∀ r ∈ l, ∀ x ∈ KK imC y r, Free sg Φ (jj r, x)
  j_priv : ∀ r ∈ l, ∀ x ∈ KK imC y r, ∀ f ∈ FU l, (y f = x → jj r ≠ imR f.1 ∧ jj r ≠ k f) ∧ (imC f.2 = x → jj r ≠ k f)
  j_row : ∀ r ∈ l, jj r ≠ imR r.1.1 ∧ jj r ≠ imR r.2.1 ∧ ∀ f ∈ corners r, jj r ≠ k f
  j_ne : ∀ r ∈ l, ∀ r' ∈ l, r ≠ r' → ∀ x ∈ KK imC y r, x ∈ KK imC y r' → jj r ≠ jj r'
  j_load : ∀ i, (l.filter fun r => jj r = i).card ≤ 2 * A
  col_load : ∀ x, (l.filter fun r => x ∈ KK imC y r).card ≤ (4 + 5 * c) * A

/-! ## The images -/

variable {sg Φ l c A}

lemma Input.exists_images (h : Input sg Φ l c A) : Nonempty (Images l A) := by
  classical
  have hX : 200 * A < Fintype.card X := by have := h.big; nlinarith [Nat.zero_le (c * A)]
  have hJ : 200 * A < Fintype.card J := lt_of_lt_of_le hX h.le
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have W1 : ∑ a : F, rowUses l (.inr a) ≤ A * (2 * A) := by
    have h1 := sum_rowUses l
    rw [Fintype.sum_sum_type] at h1
    have := h.card
    rw [show A * (2 * A) = 2 * (A * A) by ring]
    omega
  have W2 : ∑ a : Y, colUses l (.inr a) ≤ A * (2 * A) := by
    have h1 := sum_colUses l
    rw [Fintype.sum_sum_type] at h1
    have := h.card
    rw [show A * (2 * A) = 2 * (A * A) by ring]
    omega
  obtain ⟨g, -, -, g3⟩ := greedy (β := J) (univ : Finset F) (fun a => rowUses l (.inr a)) (fun _ => ∅) (fun _ _ => False)
    (fun _ _ h => h) (w₀ := A) (T := 2 * A) (q := A) (fun a _ => h.rows _) W1 (fun a _ => by simp; omega)
  -- two columns of the same rectangle
  let Nb : X ⊕ Y → Finset (X ⊕ Y) := fun s => (l.filter fun r => r.1.2 = s ∨ r.2.2 = s).image fun r =>
    if r.1.2 = s then r.2.2 else r.1.2
  have cNb : ∀ s, (Nb s).card ≤ A := fun s => card_image_le.trans (h.cols s)
  have mNb : ∀ r ∈ l, r.2.2 ∈ Nb r.1.2 ∧ r.1.2 ∈ Nb r.2.2 := by
    intro r hr
    have hne := (h.ok r hr).2
    exact ⟨mem_image.2 ⟨r, mem_filter.2 ⟨hr, Or.inl rfl⟩, if_pos rfl⟩,
      mem_image.2 ⟨r, mem_filter.2 ⟨hr, Or.inr rfl⟩, if_neg hne⟩⟩
  have sNb : ∀ s t, t ∈ Nb s → s ∈ Nb t := by
    intro s t ht
    obtain ⟨r, hr', e⟩ := mem_image.1 ht
    obtain ⟨hr, h1⟩ := mem_filter.1 hr'
    clear hr'
    split_ifs at e with h2
    · subst e; subst h2; exact (mNb r hr).2
    · have h1 := h1.resolve_left h2
      subst e; subst h1; exact (mNb r hr).1
  obtain ⟨g', g1', g2', g3'⟩ := greedy (β := X) (univ : Finset Y) (fun a => colUses l (.inr a))
    (fun a => univ.filter fun x => Sum.inl x ∈ Nb (.inr a)) (fun a b => Sum.inr b ∈ Nb (.inr a))
    (fun a b h => sNb _ _ h) (w₀ := A) (T := 2 * A) (q := A) (fun a _ => h.cols _) W2 (fun a _ => by
      have h1 : (univ.filter fun x : X => (Sum.inl x : X ⊕ Y) ∈ Nb (.inr a)).card ≤ A := by
        refine le_trans ?_ (cNb (.inr a))
        exact card_le_card_of_injOn Sum.inl (fun x hx => (mem_filter.1 hx).2) (Sum.inl_injective.injOn)
      have h2 : (univ.filter fun b : Y => (Sum.inr b : X ⊕ Y) ∈ Nb (.inr a)).card ≤ A := by
        refine le_trans ?_ (cNb (.inr a))
        exact card_le_card_of_injOn Sum.inr (fun x hx => (mem_filter.1 hx).2) (Sum.inr_injective.injOn)
      omega)
  let imR : J ⊕ F → J := Sum.elim id g
  let imC : X ⊕ Y → X := Sum.elim id g'
  have LR : ∀ i, ∑ a ∈ univ.filter (fun a => imR a = i), rowUses l a ≤ 4 * A := by
    intro i
    rw [sum_filter, Fintype.sum_sum_type, ← sum_filter, ← sum_filter]
    have h1 : ∑ a ∈ univ.filter (fun a : J => imR (.inl a) = i), rowUses l (.inl a) = rowUses l (.inl i) := by
      have : (univ.filter fun a : J => imR (.inl a) = i) = {i} := by
        ext a; rw [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
      rw [this, sum_singleton]
    have h2 := g3 i
    have h3 := h.rows (.inl i)
    change _ + ∑ a ∈ univ.filter (fun a : F => g a = i), rowUses l (.inr a) ≤ _
    omega
  have LC : ∀ x, ∑ s ∈ univ.filter (fun s => imC s = x), colUses l s ≤ 4 * A := by
    intro x
    rw [sum_filter, Fintype.sum_sum_type, ← sum_filter, ← sum_filter]
    have h1 : ∑ a ∈ univ.filter (fun a : X => imC (.inl a) = x), colUses l (.inl a) = colUses l (.inl x) := by
      have : (univ.filter fun a : X => imC (.inl a) = x) = {x} := by
        ext a; rw [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
      rw [this, sum_singleton]
    have h2 := g3' x
    have h3 := h.cols (.inl x)
    change _ + ∑ a ∈ univ.filter (fun a : Y => g' a = x), colUses l (.inr a) ≤ _
    omega
  refine ⟨⟨imR, imC, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    have hne := (h.ok r hr).2
    obtain ⟨m1, m2⟩ := mNb r hr
    rcases e1 : r.1.2 with x | b <;> rcases e2 : r.2.2 with x' | b'
    · rw [e1, e2] at hne
      exact fun e => hne (congrArg Sum.inl e)
    · rw [e1, e2] at m2
      intro e
      exact g1' b' (mem_univ _) (mem_filter.2 ⟨mem_univ _, by
        have : x = g' b' := e
        rw [← this]; exact m2⟩)
    · rw [e1, e2] at m1
      intro e
      exact g1' b (mem_univ _) (mem_filter.2 ⟨mem_univ _, by
        have : g' b = x' := e
        rw [this]; exact m1⟩)
    · rw [e1, e2] at m1 hne
      exact g2' b (mem_univ _) b' (mem_univ _) (fun e => hne (congrArg Sum.inr e)) m1
  · intro i
    have : ((Used l).filter fun q => imR q.1 = i).card ≤
        ∑ a ∈ univ.filter (fun a => imR a = i), ((Used l).filter fun q => q.1 = a).card := by
      refine (card_le_card fun q hq => ?_).trans card_biUnion_le
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      exact mem_biUnion.2 ⟨q.1, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨h1, rfl⟩⟩
    refine this.trans ((sum_le_sum fun a _ => card_Used_row l a).trans ?_)
    rw [← sum_mul]
    have := LR i
    omega
  · intro x
    have : ((Used l).filter fun q => imC q.2 = x).card ≤
        ∑ a ∈ univ.filter (fun a => imC a = x), ((Used l).filter fun q => q.2 = a).card := by
      refine (card_le_card fun q hq => ?_).trans card_biUnion_le
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      exact mem_biUnion.2 ⟨q.2, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨h1, rfl⟩⟩
    refine this.trans ((sum_le_sum fun a _ => card_Used_col l a).trans ?_)
    rw [← sum_mul]
    have := LC x
    omega
  · intro x
    refine le_trans ?_ (LC x)
    refine (card_le_card fun r hr => ?_).trans card_biUnion_le
    obtain ⟨h1, h2 | h2⟩ := mem_filter.1 hr
    · exact mem_biUnion.2 ⟨r.1.2, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨h1, Or.inl rfl⟩⟩
    · exact mem_biUnion.2 ⟨r.2.2, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨h1, Or.inr rfl⟩⟩

/-! ## The private paths and the auxiliary rows -/

lemma card_bad_row (h : Input sg Φ l c A) (i : J) : (univ.filter fun x => ¬Free sg Φ (i, x)).card ≤ 2 * A := by
  have : (univ.filter fun x => ¬Free sg Φ (i, x)) ⊆ (univ.filter fun x => sg (i, x) ≠ 0) ∪
      univ.filter fun x => (i, x) ∈ Φ := by
    intro x hx
    have := (mem_filter.1 hx).2
    unfold Free at this
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have h1 := (card_le_card this).trans (card_union_le _ _)
  have := h.sgr i
  have := h.phr i
  omega

lemma card_bad_col (h : Input sg Φ l c A) (x : X) : (univ.filter fun i => ¬Free sg Φ (i, x)).card ≤ 2 * A := by
  have : (univ.filter fun i => ¬Free sg Φ (i, x)) ⊆ (univ.filter fun i => sg (i, x) ≠ 0) ∪
      univ.filter fun i => (i, x) ∈ Φ := by
    intro i hi
    have := (mem_filter.1 hi).2
    unfold Free at this
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have h1 := (card_le_card this).trans (card_union_le _ _)
  have := h.sgc x
  have := h.phc x
  omega

theorem Input.exists_data (h : Input sg Φ l c A) : Nonempty (Data sg Φ l c A) := by
  classical
  obtain ⟨I⟩ := h.exists_images
  have A1 := h.one
  have hX := h.big
  have hJ : (200 + 40 * c) * A < Fintype.card J := lt_of_lt_of_le hX h.le
  have ex : (200 + 40 * c) * A = 200 * A + 40 * (c * A) := by ring
  rw [ex] at hX hJ
  have cA : c ≤ c * A := Nat.le_mul_of_pos_right c A1
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have FUU : FU l ⊆ Used l := filter_subset _ _
  have WF : ∑ _f ∈ FU l, 1 ≤ A * (4 * A) := by
    rw [sum_const, smul_eq_mul, mul_one]
    have h1 := (card_le_card FUU).trans (card_Used l)
    have := h.card
    rw [show A * (4 * A) = 4 * (A * A) by ring]
    omega
  have ul : ∀ f, (l.filter fun r => f ∈ corners r).card ≤ c := fun f => (uses_eq l f) ▸ h.uses_le f
  -- the columns `y f`
  obtain ⟨Ny, hNy⟩ : ∃ N : (J ⊕ F) × (X ⊕ Y) → (J ⊕ F) × (X ⊕ Y) → Prop,
      ∀ f f', N f f' ↔ (I.imR f.1 = I.imR f'.1 ∨ ∃ r ∈ l, f ∈ corners r ∧ f' ∈ corners r) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨y, y1, y2, y3⟩ := greedy (β := X) (FU l) (fun _ => 1)
    (fun f => (univ.filter fun x => ¬Free sg Φ (I.imR f.1, x)) ∪
      (l.filter fun r => f ∈ corners r).biUnion fun r => {I.imC r.1.2, I.imC r.2.2})
    Ny (fun f f' hf => by
      rcases (hNy _ _).1 hf with hf | ⟨r, hr, h1, h2⟩
      exacts [(hNy _ _).2 (Or.inl hf.symm), (hNy _ _).2 (Or.inr ⟨r, hr, h2, h1⟩)])
    (w₀ := A) (T := 4 * A) (q := A) (fun _ _ => A1) WF (fun f _ => by
      refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (card_le_card
        (t := ((Used l).filter fun q => I.imR q.1 = I.imR f.1) ∪ (l.filter fun r => f ∈ corners r).biUnion corners)
        fun f' hf' => ?_) _) _) ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hf'
        rcases (hNy _ _).1 h2 with h2 | ⟨r, hr, h2, h3⟩
        · exact mem_union_left _ (mem_filter.2 ⟨FUU h1, h2.symm⟩)
        · exact mem_union_right _ (mem_biUnion.2 ⟨r, mem_filter.2 ⟨hr, h2⟩, h3⟩)
      have h1 := card_union_le (univ.filter fun x => ¬Free sg Φ (I.imR f.1, x))
        ((l.filter fun r => f ∈ corners r).biUnion fun r => {I.imC r.1.2, I.imC r.2.2})
      have h2 := card_bad_row h (I.imR f.1)
      have h3 : ((l.filter fun r => f ∈ corners r).biUnion fun r => ({I.imC r.1.2, I.imC r.2.2} : Finset X)).card ≤ c * 2 :=
        (card_biUnion_le_card_mul _ _ 2 fun r _ => card_le_two).trans (Nat.mul_le_mul_right _ (ul f))
      have h5 := card_union_le ((Used l).filter fun q => I.imR q.1 = I.imR f.1)
        ((l.filter fun r => f ∈ corners r).biUnion corners)
      have h6 := I.loadR (I.imR f.1)
      have h7 : ((l.filter fun r => f ∈ corners r).biUnion corners).card ≤ c * 4 :=
        (card_biUnion_le_card_mul _ _ 4 fun r _ => card_corners r).trans (Nat.mul_le_mul_right _ (ul f))
      omega)
  have yL : ∀ x, ((FU l).filter fun f => y f = x).card ≤ 5 * A := by
    intro x
    have := y3 x
    rw [sum_const, smul_eq_mul, mul_one] at this
    omega
  have cL : ∀ x, ((FU l).filter fun f => I.imC f.2 = x).card ≤ 8 * A := fun x =>
    (card_le_card (filter_subset_filter _ FUU)).trans (I.loadC x)
  -- the rows `k f`
  obtain ⟨k, k1, k2, k3⟩ := greedy (β := J) (FU l) (fun _ => 1)
    (fun f => ((univ.filter fun i => ¬Free sg Φ (i, y f)) ∪ univ.filter fun i => ¬Free sg Φ (i, I.imC f.2)) ∪
      (((FU l).filter fun f' => y f' = y f).image (fun f' => I.imR f'.1) ∪
        ((FU l).filter fun f' => y f' = I.imC f.2).image fun f' => I.imR f'.1))
    (fun f f' => (y f = y f' ∨ y f = I.imC f'.2) ∨ (I.imC f.2 = y f' ∨ I.imC f.2 = I.imC f'.2))
    (fun f f' hf => by
      rcases hf with (hf | hf) | (hf | hf)
      exacts [Or.inl (Or.inl hf.symm), Or.inr (Or.inl hf.symm), Or.inl (Or.inr hf.symm), Or.inr (Or.inr hf.symm)])
    (w₀ := A) (T := 4 * A) (q := A) (fun _ _ => A1) WF (fun f _ => by
      refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (card_le_card
        (t := (((FU l).filter fun f' => y f' = y f) ∪ (FU l).filter fun f' => I.imC f'.2 = y f) ∪
          (((FU l).filter fun f' => y f' = I.imC f.2) ∪ (FU l).filter fun f' => I.imC f'.2 = I.imC f.2))
        fun f' hf' => ?_) _) _) ?_
      · obtain ⟨h1, (h2 | h2) | (h2 | h2)⟩ := mem_filter.1 hf'
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h1, h2.symm⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨h1, h2.symm⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨h1, h2.symm⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨h1, h2.symm⟩))
      have h1 := card_union_le ((univ.filter fun i => ¬Free sg Φ (i, y f)) ∪ univ.filter fun i => ¬Free sg Φ (i, I.imC f.2))
        (((FU l).filter fun f' => y f' = y f).image (fun f' => I.imR f'.1) ∪
        ((FU l).filter fun f' => y f' = I.imC f.2).image fun f' => I.imR f'.1)
      have h2 := card_union_le (univ.filter fun i => ¬Free sg Φ (i, y f)) (univ.filter fun i => ¬Free sg Φ (i, I.imC f.2))
      have h3 := card_union_le (((FU l).filter fun f' => y f' = y f).image (fun f' => I.imR f'.1))
        (((FU l).filter fun f' => y f' = I.imC f.2).image fun f' => I.imR f'.1)
      have h4 := card_bad_col h (y f)
      have h5 := card_bad_col h (I.imC f.2)
      have h6 : (((FU l).filter fun f' => y f' = y f).image (fun f' => I.imR f'.1)).card ≤ 5 * A := card_image_le.trans (yL _)
      have h7 : (((FU l).filter fun f' => y f' = I.imC f.2).image (fun f' => I.imR f'.1)).card ≤ 5 * A :=
        card_image_le.trans (yL _)
      have h9 := card_union_le (((FU l).filter fun f' => y f' = y f) ∪ (FU l).filter fun f' => I.imC f'.2 = y f)
        (((FU l).filter fun f' => y f' = I.imC f.2) ∪ (FU l).filter fun f' => I.imC f'.2 = I.imC f.2)
      have h10 := card_union_le ((FU l).filter fun f' => y f' = y f) ((FU l).filter fun f' => I.imC f'.2 = y f)
      have h11 := card_union_le ((FU l).filter fun f' => y f' = I.imC f.2) ((FU l).filter fun f' => I.imC f'.2 = I.imC f.2)
      have := yL (y f)
      have := yL (I.imC f.2)
      have := cL (y f)
      have := cL (I.imC f.2)
      omega)
  have kL : ∀ i, ((FU l).filter fun f => k f = i).card ≤ 5 * A := by
    intro i
    have := k3 i
    rw [sum_const, smul_eq_mul, mul_one] at this
    omega
  -- the rows `jj r`
  have cK : ∀ r, (KK I.imC y r).card ≤ 6 := by
    intro r
    refine (card_union_le _ _).trans ?_
    have h1 : ({I.imC r.1.2, I.imC r.2.2} : Finset X).card ≤ 2 := card_le_two
    have h2 : (((corners r).filter fun q => ¬IsReal q).image y).card ≤ 4 :=
      card_image_le.trans ((card_filter_le _ _).trans (card_corners r))
    omega
  have colL : ∀ x, (l.filter fun r => x ∈ KK I.imC y r).card ≤ 4 * A + 5 * A * c := by
    intro x
    have h1 : (l.filter fun r => x ∈ KK I.imC y r) ⊆ (l.filter fun r => I.imC r.1.2 = x ∨ I.imC r.2.2 = x) ∪
        ((FU l).filter fun f => y f = x).biUnion fun f => l.filter fun r => f ∈ corners r := by
      intro r hr
      obtain ⟨h1, h2⟩ := mem_filter.1 hr
      rcases mem_union.1 h2 with h2 | h2
      · refine mem_union_left _ (mem_filter.2 ⟨h1, ?_⟩)
        simp only [mem_insert, mem_singleton] at h2
        rcases h2 with h2 | h2
        exacts [Or.inl h2.symm, Or.inr h2.symm]
      · obtain ⟨f, hf, e⟩ := mem_image.1 h2
        obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
        exact mem_union_right _ (mem_biUnion.2 ⟨f, mem_filter.2 ⟨mem_filter.2 ⟨mem_Used.2 ⟨r, h1, hf1⟩, hf2⟩, e⟩,
          mem_filter.2 ⟨h1, hf1⟩⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add (I.loadl x) ?_))
    exact (card_biUnion_le_card_mul _ _ c fun f _ => ul f).trans (Nat.mul_le_mul_right _ (yL x))
  let Bx : X → Finset J := fun x => ((univ.filter fun i => ¬Free sg Φ (i, x)) ∪
    ((FU l).filter fun f => y f = x).image fun f => I.imR f.1) ∪
      (((FU l).filter fun f => y f = x).image k ∪ ((FU l).filter fun f => I.imC f.2 = x).image k)
  have cB : ∀ x, (Bx x).card ≤ 20 * A := by
    intro x
    have h1 := card_union_le ((univ.filter fun i => ¬Free sg Φ (i, x)) ∪ ((FU l).filter fun f => y f = x).image fun f => I.imR f.1)
      (((FU l).filter fun f => y f = x).image k ∪ ((FU l).filter fun f => I.imC f.2 = x).image k)
    have h2 := card_union_le (univ.filter fun i => ¬Free sg Φ (i, x)) (((FU l).filter fun f => y f = x).image fun f => I.imR f.1)
    have h3 := card_union_le (((FU l).filter fun f => y f = x).image k) (((FU l).filter fun f => I.imC f.2 = x).image k)
    have h4 := card_bad_col h x
    have h5 : (((FU l).filter fun f => y f = x).image fun f => I.imR f.1).card ≤ 5 * A := card_image_le.trans (yL x)
    have h6 : (((FU l).filter fun f => y f = x).image k).card ≤ 5 * A := card_image_le.trans (yL x)
    have h7 : (((FU l).filter fun f => I.imC f.2 = x).image k).card ≤ 8 * A := card_image_le.trans (cL x)
    change (((univ.filter fun i => ¬Free sg Φ (i, x)) ∪ ((FU l).filter fun f => y f = x).image fun f => I.imR f.1) ∪
      (((FU l).filter fun f => y f = x).image k ∪ ((FU l).filter fun f => I.imC f.2 = x).image k)).card ≤ _
    omega
  have WL : ∑ _r ∈ l, 1 ≤ A * A := by
    rw [sum_const, smul_eq_mul, mul_one]; exact h.card
  obtain ⟨jj, j1, j2, j3⟩ := greedy (β := J) l (fun _ => 1)
    (fun r => (KK I.imC y r).biUnion Bx ∪ ({I.imR r.1.1, I.imR r.2.1} ∪ (corners r).image k))
    (fun r r' => ∃ x ∈ KK I.imC y r, x ∈ KK I.imC y r')
    (fun r r' ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩)
    (w₀ := A) (T := A) (q := A) (fun _ _ => A1) WL (fun r _ => by
      refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (card_le_card
        (t := (KK I.imC y r).biUnion fun x => l.filter fun r' => x ∈ KK I.imC y r') fun r' hr' => ?_) _) _) ?_
      · obtain ⟨h1, x, h2, h3⟩ := mem_filter.1 hr'
        exact mem_biUnion.2 ⟨x, h2, mem_filter.2 ⟨h1, h3⟩⟩
      have h1 := card_union_le ((KK I.imC y r).biUnion Bx) ({I.imR r.1.1, I.imR r.2.1} ∪ (corners r).image k)
      have h2 := card_union_le ({I.imR r.1.1, I.imR r.2.1} : Finset J) ((corners r).image k)
      have h3 : ({I.imR r.1.1, I.imR r.2.1} : Finset J).card ≤ 2 := card_le_two
      have h4 : ((corners r).image k).card ≤ 4 := card_image_le.trans (card_corners r)
      have h5 : ((KK I.imC y r).biUnion Bx).card ≤ 6 * (20 * A) :=
        (card_biUnion_le_card_mul _ _ _ fun x _ => cB x).trans (Nat.mul_le_mul_right _ (cK r))
      have h7 : ((KK I.imC y r).biUnion fun x => l.filter fun r' => x ∈ KK I.imC y r').card ≤ 6 * (4 * A + 5 * A * c) :=
        (card_biUnion_le_card_mul _ _ _ fun x _ => colL x).trans (Nat.mul_le_mul_right _ (cK r))
      have h8 : 6 * (4 * A + 5 * A * c) = 24 * A + 30 * (c * A) := by ring
      omega)
  have memFU : ∀ r ∈ l, ∀ f ∈ corners r, ¬IsReal f → f ∈ FU l := fun r hr f hf hn =>
    mem_filter.2 ⟨mem_Used.2 ⟨r, hr, hf⟩, hn⟩
  refine ⟨{ I with
    y := y, k := k, jj := jj
    y_free := ?_, y_col := ?_, y_row := ?_, y_rect := ?_, y_load := yL, k_free := ?_, k_im := ?_, k_ne := ?_, k_load := kL
    j_free := ?_, j_priv := ?_, j_row := ?_, j_ne := ?_, j_load := ?_, col_load := ?_ }⟩
  · intro f hf
    by_contra hn
    exact y1 f hf (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hn⟩))
  · intro r hr f hf hn
    have h1 := y1 f (memFU r hr f hf hn)
    constructor <;> intro e <;>
      exact h1 (mem_union_right _ (mem_biUnion.2 ⟨r, mem_filter.2 ⟨hr, hf⟩, by simp [e]⟩))
  · intro f hf f' hf' hne e
    exact y2 f hf f' hf' hne ((hNy _ _).2 (Or.inl e))
  · intro r hr f hf f' hf' hn hn' hne
    exact y2 f (memFU r hr f hf hn) f' (memFU r hr f' hf' hn') hne ((hNy _ _).2 (Or.inr ⟨r, hr, hf, hf'⟩))
  · intro f hf
    have h1 := k1 f hf
    constructor <;> by_contra hn
    · exact h1 (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hn⟩)))
    · exact h1 (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hn⟩)))
  · intro f hf f' hf' e
    have h1 := k1 f hf
    constructor <;> intro e'
    · exact h1 (mem_union_right _ (mem_union_left _ (mem_image.2 ⟨f', mem_filter.2 ⟨hf', e'.symm⟩, e.symm⟩)))
    · exact h1 (mem_union_right _ (mem_union_right _ (mem_image.2 ⟨f', mem_filter.2 ⟨hf', e'.symm⟩, e.symm⟩)))
  · intro f hf f' hf' hne e
    have h1 := k2 f hf f' hf' hne
    refine ⟨fun h => h1 (Or.inl (Or.inl h)) e, fun h => h1 (Or.inl (Or.inr h)) e, fun h => h1 (Or.inr (Or.inl h)) e,
      fun h => h1 (Or.inr (Or.inr h)) e⟩
  · intro r hr x hx
    by_contra hn
    exact j1 r hr (mem_union_left _ (mem_biUnion.2 ⟨x, hx, mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hn⟩))⟩))
  · intro r hr x hx f hf
    have h1 := j1 r hr
    refine ⟨fun e => ⟨fun e' => ?_, fun e' => ?_⟩, fun e e' => ?_⟩
    · exact h1 (mem_union_left _ (mem_biUnion.2 ⟨x, hx, mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨f, mem_filter.2 ⟨hf, e⟩, e'.symm⟩))⟩))
    · exact h1 (mem_union_left _ (mem_biUnion.2 ⟨x, hx, mem_union_right _ (mem_union_left _
        (mem_image.2 ⟨f, mem_filter.2 ⟨hf, e⟩, e'.symm⟩))⟩))
    · exact h1 (mem_union_left _ (mem_biUnion.2 ⟨x, hx, mem_union_right _ (mem_union_right _
        (mem_image.2 ⟨f, mem_filter.2 ⟨hf, e⟩, e'.symm⟩))⟩))
  · intro r hr
    have h1 := j1 r hr
    refine ⟨fun e => ?_, fun e => ?_, fun f hf e => ?_⟩
    · exact h1 (mem_union_right _ (mem_union_left _ (by simp [e])))
    · exact h1 (mem_union_right _ (mem_union_left _ (by simp [e])))
    · exact h1 (mem_union_right _ (mem_union_right _ (mem_image.2 ⟨f, hf, e.symm⟩)))
  · intro r hr r' hr' hne x hx hx'
    exact j2 r hr r' hr' hne ⟨x, hx, hx'⟩
  · intro i
    have := j3 i
    rw [sum_const, smul_eq_mul, mul_one] at this
    omega
  · intro x
    refine (colL x).trans_eq ?_
    ring

end Groups.RectProof
