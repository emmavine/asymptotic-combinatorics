module

public import TwoFactorizations.SmallBlockMatch
public import OneFactorizations.Common.Cells

/-!
# Several cells of half-edges: no loop, no common edge, no double edge (upper bound)

Cells `c : ι`, sets `S c` of half-edges `(v, ε)`, independent uniform matchings `τ c ∈ mOn (S c)`. The loops are
excluded first, then the coincidences between two cells one at a time, then the double edges cell by cell.
-/

@[expose] public section

namespace TwoFactorizations.Cell

open Finset Equiv
open OneFactorizations.Common (mOn avB avE mem_mOn mem_avB mOn_apply_mem mOn_eq_iff Om mem_Om fiber_le avoid_estimate)
open scoped Classical

noncomputable section

variable {N : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- An edge of the cell `p.1`, from the half-edge `p.2.1` to the half-edge `p.2.2`. -/
abbrev LE (ι : Type*) (N : ℕ) := ι × ((Fin N × Fin 2) × (Fin N × Fin 2))

/-- The edge `p` is used by the matching of its cell. -/
def On (τ : ι → Perm (Fin N × Fin 2)) (p : LE ι N) : Prop := τ p.1 p.2.1 = p.2.2

/-- The coincidences: two edges of two cells, with the same ends `u < v`. -/
def Evs (S : ι → Finset (Fin N × Fin 2)) : Finset (LE ι N × LE ι N) :=
  univ.filter fun t => t.1.1 < t.2.1 ∧ t.1.2.1.1 < t.1.2.2.1 ∧ (t.2.2.1.1 = t.1.2.1.1 ∧ t.2.2.2.1 = t.1.2.2.1) ∧
    (t.1.2.1 ∈ S t.1.1 ∧ t.1.2.2 ∈ S t.1.1) ∧ t.2.2.1 ∈ S t.2.1 ∧ t.2.2.2 ∈ S t.2.1

/-- The loops. -/
def lpB (x y : Fin N × Fin 2) : Prop := x ≠ y ∧ x.1 = y.1

/-- No loop, and no coincidence of `D`. -/
def Good (D : Finset (LE ι N × LE ι N)) (τ : ι → Perm (Fin N × Fin 2)) : Prop :=
  (∀ c x, ¬lpB x (τ c x)) ∧ ∀ t ∈ D, ¬(On τ t.1 ∧ On τ t.2)

/-- The edges which the matching of the cell `b` may not use, given the other cells. -/
def Bl (D : Finset (LE ι N × LE ι N)) (τ : ι → Perm (Fin N × Fin 2)) (b : ι) (x y : Fin N × Fin 2) : Prop :=
  lpB x y ∨ ∃ t ∈ D, (t.1.1 = b ∧ On τ t.2 ∧ (t.1.2 = (x, y) ∨ t.1.2 = (y, x))) ∨
    (t.2.1 = b ∧ On τ t.1 ∧ (t.2.2 = (x, y) ∨ t.2.2 = (y, x)))

/-- The part of `Good` which does not depend on the cell `b`. -/
def G0 (D : Finset (LE ι N × LE ι N)) (b : ι) (τ : ι → Perm (Fin N × Fin 2)) : Prop :=
  (∀ c, c ≠ b → ∀ x, ¬lpB x (τ c x)) ∧ ∀ t ∈ D, t.1.1 ≠ b → t.2.1 ≠ b → ¬(On τ t.1 ∧ On τ t.2)

variable {S : ι → Finset (Fin N × Fin 2)} {D : Finset (LE ι N × LE ι N)}

lemma mem_Evs {t : LE ι N × LE ι N} : t ∈ Evs S ↔
    t.1.1 < t.2.1 ∧ t.1.2.1.1 < t.1.2.2.1 ∧ (t.2.2.1.1 = t.1.2.1.1 ∧ t.2.2.2.1 = t.1.2.2.1) ∧
      (t.1.2.1 ∈ S t.1.1 ∧ t.1.2.2 ∈ S t.1.1) ∧ t.2.2.1 ∈ S t.2.1 ∧ t.2.2.2 ∈ S t.2.1 := by
  simp [Evs]

lemma on_update_ne {τ : ι → Perm (Fin N × Fin 2)} {b : ι} {σ : Perm (Fin N × Fin 2)} {p : LE ι N} (h : p.1 ≠ b) :
    On (Function.update τ b σ) p ↔ On τ p := by
  unfold On; rw [Function.update_of_ne h]

lemma on_update_eq {τ : ι → Perm (Fin N × Fin 2)} {σ : Perm (Fin N × Fin 2)} {p : LE ι N} {b : ι} (h : p.1 = b) :
    On (Function.update τ b σ) p ↔ σ p.2.1 = p.2.2 := by
  subst h; unfold On; rw [Function.update_self]

lemma good_update (hD : D ⊆ Evs S) {b : ι} {τ : ι → Perm (Fin N × Fin 2)} {σ : Perm (Fin N × Fin 2)}
    (hσ : σ ∈ mOn (S b)) :
    Good D (Function.update τ b σ) ↔ G0 D b τ ∧ ∀ v, ¬Bl D τ b v (σ v) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun c hc x => ?_, fun t ht a1 a2 => ?_⟩, fun v hv => ?_⟩
    · have := h1 c x
      rwa [Function.update_of_ne hc] at this
    · have := h2 t ht
      rwa [on_update_ne a1, on_update_ne a2] at this
    · rcases hv with hv | ⟨t, ht, ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩⟩
      · have := h1 b v
        rw [Function.update_self] at this
        exact this hv
      · have hlt := (mem_Evs.1 (hD ht)).1
        refine h2 t ht ⟨(on_update_eq a1).2 ?_, (on_update_ne (by rw [← a1]; exact hlt.ne')).2 a2⟩
        rcases a3 with a3 | a3 <;> rw [a3]
        exact (mOn_eq_iff hσ).1 rfl
      · have hlt := (mem_Evs.1 (hD ht)).1
        refine h2 t ht ⟨(on_update_ne (by rw [← a1]; exact hlt.ne)).2 a2, (on_update_eq a1).2 ?_⟩
        rcases a3 with a3 | a3 <;> rw [a3]
        exact (mOn_eq_iff hσ).1 rfl
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun c x => ?_, fun t ht => ?_⟩
    · by_cases hc : c = b
      · subst hc
        rw [Function.update_self]
        exact fun h => h3 x (Or.inl h)
      · rw [Function.update_of_ne hc]; exact h1 c hc x
    · have hlt := (mem_Evs.1 (hD ht)).1
      rintro ⟨a, a'⟩
      by_cases e1 : t.1.1 = b
      · have e2 : t.2.1 ≠ b := by rw [← e1]; exact hlt.ne'
        rw [on_update_eq e1] at a
        rw [on_update_ne e2] at a'
        exact h3 t.1.2.1 (Or.inr ⟨t, ht, Or.inl ⟨e1, a', Or.inl (Prod.ext rfl a.symm)⟩⟩)
      by_cases e2 : t.2.1 = b
      · rw [on_update_eq e2] at a'
        rw [on_update_ne e1] at a
        exact h3 t.2.2.1 (Or.inr ⟨t, ht, Or.inr ⟨e2, a, Or.inl (Prod.ext rfl a'.symm)⟩⟩)
      rw [on_update_ne e1] at a
      rw [on_update_ne e2] at a'
      exact h2 t ht e1 e2 ⟨a, a'⟩

lemma bl_update (hD : D ⊆ Evs S) {b : ι} {τ : ι → Perm (Fin N × Fin 2)} {σ : Perm (Fin N × Fin 2)}
    {x y : Fin N × Fin 2} : Bl D (Function.update τ b σ) b x y ↔ Bl D τ b x y := by
  unfold Bl
  refine or_congr_right (exists_congr fun t => and_congr_right fun ht => ?_)
  have hlt := (mem_Evs.1 (hD ht)).1
  refine or_congr (and_congr_right fun h => ?_) (and_congr_right fun h => ?_)
  · rw [on_update_ne (by rw [← h]; exact hlt.ne')]
  · rw [on_update_ne (by rw [← h]; exact hlt.ne)]

lemma lpB_symm {x y : Fin N × Fin 2} (h : lpB x y) : lpB y x := ⟨h.1.symm, h.2.symm⟩

lemma bl_symm (τ : ι → Perm (Fin N × Fin 2)) (b : ι) (v w : Fin N × Fin 2) (h : Bl D τ b v w) : Bl D τ b w v := by
  rcases h with h | ⟨t, ht, ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩⟩
  · exact Or.inl (lpB_symm h)
  · exact Or.inr ⟨t, ht, Or.inl ⟨a1, a2, a3.symm⟩⟩
  · exact Or.inr ⟨t, ht, Or.inr ⟨a1, a2, a3.symm⟩⟩

lemma bl_irrefl (hD : D ⊆ Evs S) (τ : ι → Perm (Fin N × Fin 2)) (b : ι) (v : Fin N × Fin 2) : ¬Bl D τ b v v := by
  rintro (h | ⟨t, ht, ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩⟩)
  · exact h.1 rfl
  · obtain ⟨_, h2, _⟩ := mem_Evs.1 (hD ht)
    rw [or_self] at a3
    rw [a3] at h2
    exact lt_irrefl _ h2
  · obtain ⟨_, h2, ⟨h3, h4⟩, _⟩ := mem_Evs.1 (hD ht)
    rw [or_self] at a3
    rw [a3] at h3 h4
    rw [← h3, ← h4] at h2
    exact lt_irrefl _ h2

/-- A blocked edge between two vertices `u < v` comes from an event of `D` whose other edge is used. -/
lemma bl_oriented (hD : D ⊆ Evs S) {τ : ι → Perm (Fin N × Fin 2)} {b : ι} {x y : Fin N × Fin 2} (hxy : x.1 < y.1)
    (h : Bl D τ b x y) : ∃ p : LE ι N, p.1 ≠ b ∧ On τ p ∧ p.2.1.1 = x.1 ∧ p.2.2.1 = y.1 ∧
      ((((b, (x, y)), p) ∈ D) ∨ ((p, (b, (x, y))) ∈ D)) := by
  rcases h with h | ⟨t, ht, ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩⟩
  · exact absurd h.2 hxy.ne
  · obtain ⟨h1, h2, ⟨h3, h4⟩, _⟩ := mem_Evs.1 (hD ht)
    rcases a3 with a3 | a3
    · refine ⟨t.2, by rw [← a1]; exact h1.ne', a2, by rw [h3, a3], by rw [h4, a3], Or.inl ?_⟩
      have : t = ((b, (x, y)), t.2) := Prod.ext (Prod.ext a1 a3) rfl
      rwa [← this]
    · rw [a3] at h2; exact absurd h2 hxy.not_gt
  · obtain ⟨h1, h2, ⟨h3, h4⟩, _⟩ := mem_Evs.1 (hD ht)
    rcases a3 with a3 | a3
    · refine ⟨t.1, by rw [← a1]; exact h1.ne, a2, by rw [← h3, a3], by rw [← h4, a3], Or.inr ?_⟩
      have : t = (t.1, (b, (x, y))) := Prod.ext rfl (Prod.ext a1 a3)
      rwa [← this]
    · rw [← h3, ← h4, a3] at h2; exact absurd h2 hxy.not_gt

/-- The degree of the blocked relation. -/
lemma bl_deg (hD : D ⊆ Evs S) {τ : ι → Perm (Fin N × Fin 2)} (hτ : τ ∈ Om S) (b : ι) (T : Finset (Fin N × Fin 2))
    (v : Fin N × Fin 2) : (T.filter (Bl D τ b v)).card ≤ 4 * Fintype.card ι + 2 := by
  have hinv : ∀ c x, τ c (τ c x) = x := fun c => (mem_mOn.1 (mem_Om.1 hτ c)).1
  have sub : T.filter (Bl D τ b v) ⊆
      (univ.image fun z : ι × Fin 2 × Fin 2 => ((τ z.1 (v.1, z.2.1)).1, z.2.2)) ∪
        univ.image fun ε : Fin 2 => (v.1, ε) := by
    intro y hy
    rw [mem_union, mem_image, mem_image]
    have key : ∀ p : LE ι N, On τ p → (p.2.1.1 = v.1 ∧ p.2.2.1 = y.1) ∨ (p.2.1.1 = y.1 ∧ p.2.2.1 = v.1) →
        ∃ z ∈ (univ : Finset (ι × Fin 2 × Fin 2)), ((τ z.1 (v.1, z.2.1)).1, z.2.2) = y := by
      rintro ⟨c, x, w⟩ hp (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · have hp : τ c x = w := hp
        refine ⟨(c, x.2, y.2), mem_univ _, ?_⟩
        dsimp only at e1 e2 ⊢
        rw [← e1, hp, e2]
      · have hp : τ c x = w := hp
        refine ⟨(c, w.2, y.2), mem_univ _, ?_⟩
        dsimp only at e1 e2 ⊢
        rw [← e2, ← hp, hinv, e1]
    rcases (mem_filter.1 hy).2 with h | ⟨t, ht, ⟨_, a2, a3⟩ | ⟨_, a2, a3⟩⟩
    · exact Or.inr ⟨y.2, mem_univ _, by rw [h.2]⟩
    · obtain ⟨_, _, ⟨h3, h4⟩, _⟩ := mem_Evs.1 (hD ht)
      refine Or.inl (key t.2 a2 ?_)
      rcases a3 with a3 | a3 <;> rw [a3] at h3 h4
      · exact Or.inl ⟨h3, h4⟩
      · exact Or.inr ⟨h3, h4⟩
    · obtain ⟨_, _, ⟨h3, h4⟩, _⟩ := mem_Evs.1 (hD ht)
      refine Or.inl (key t.1 a2 ?_)
      rcases a3 with a3 | a3 <;> rw [a3] at h3 h4
      · exact Or.inl ⟨h3.symm, h4.symm⟩
      · exact Or.inr ⟨h3.symm, h4.symm⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_image_le.trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring
  · refine card_image_le.trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin]

/-- The bound of the degree of the blocked relation. -/
def dl (ι : Type*) [Fintype ι] : ℕ := 4 * Fintype.card ι + 2

/-- `Finset.filter` with a fixed (classical) decidability instance. -/
def Fl {β : Type*} (s : Finset β) (P : β → Prop) : Finset β := s.filter P

lemma mem_Fl {β : Type*} {s : Finset β} {P : β → Prop} {x : β} : x ∈ Fl s P ↔ x ∈ s ∧ P x := by
  unfold Fl; exact mem_filter

lemma Fl_eq {β : Type*} (s : Finset β) (P : β → Prop) [DecidablePred P] : s.filter P = Fl s P := by
  ext x; rw [mem_filter, mem_Fl]

lemma Fl_congr {β : Type*} {s : Finset β} {P Q : β → Prop} (h : ∀ x ∈ s, P x ↔ Q x) : Fl s P = Fl s Q := by
  ext x; rw [mem_Fl, mem_Fl]; exact and_congr_right (h x)

lemma Fl_Fl {β : Type*} (s : Finset β) (P Q : β → Prop) : Fl (Fl s P) Q = Fl s fun x => P x ∧ Q x := by
  ext x; rw [mem_Fl, mem_Fl, mem_Fl, and_assoc]

lemma Fl_mono {β : Type*} {s : Finset β} {P Q : β → Prop} (h : ∀ x ∈ s, P x → Q x) :
    ((Fl s P).card : ℝ) ≤ (Fl s Q).card := by
  refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
  rw [mem_Fl] at hx ⊢
  exact ⟨hx.1, h x hx.1 hx.2⟩

lemma fiber_le' {b : ι} {P Q : (ι → Perm (Fin N × Fin 2)) → Prop} {r : ℝ}
    (h : ∀ τ ∈ Om S, ((Fl (mOn (S b)) fun σ => P (Function.update τ b σ)).card : ℝ) ≤
      r * (Fl (mOn (S b)) fun σ => Q (Function.update τ b σ)).card) :
    ((Fl (Om S) P).card : ℝ) ≤ r * (Fl (Om S) Q).card := by
  rw [← Fl_eq, ← Fl_eq]
  refine fiber_le (b := b) fun τ hτ => ?_
  have := h τ hτ
  rw [← Fl_eq, ← Fl_eq] at this
  exact this

/-- The fibre over the other cells. -/
lemma fibre_eq (hD : D ⊆ Evs S) (b : ι) {P : (ι → Perm (Fin N × Fin 2)) → Prop}
    (hP : ∀ τ, ∀ σ ∈ mOn (S b), P (Function.update τ b σ) ↔ P τ) {τ : ι → Perm (Fin N × Fin 2)}
    (R : Perm (Fin N × Fin 2) → Prop) (hg : G0 D b τ ∧ P τ) :
    Fl (mOn (S b)) (fun σ => (Good D (Function.update τ b σ) ∧ P (Function.update τ b σ)) ∧ R (Function.update τ b σ b)) =
      Fl (avB (S b) (Bl D τ b)) R := by
  ext σ
  rw [mem_Fl, mem_Fl, mem_avB, Function.update_self]
  constructor
  · rintro ⟨h1, ⟨h2, _⟩, h3⟩
    exact ⟨⟨h1, ((good_update hD h1).1 h2).2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, ⟨(good_update hD h1).2 ⟨hg.1, h2⟩, (hP _ _ h1).2 hg.2⟩, h3⟩

lemma fibre_empty (hD : D ⊆ Evs S) (b : ι) {P : (ι → Perm (Fin N × Fin 2)) → Prop}
    (hP : ∀ τ, ∀ σ ∈ mOn (S b), P (Function.update τ b σ) ↔ P τ) {τ : ι → Perm (Fin N × Fin 2)}
    (R : Perm (Fin N × Fin 2) → Prop) (hg : ¬(G0 D b τ ∧ P τ)) :
    Fl (mOn (S b)) (fun σ => (Good D (Function.update τ b σ) ∧ P (Function.update τ b σ)) ∧ R (Function.update τ b σ b)) =
      ∅ := by
  refine eq_empty_of_forall_notMem fun σ hσ => ?_
  rw [mem_Fl] at hσ
  obtain ⟨hσ, ⟨h1, h2⟩, _⟩ := hσ
  exact hg ⟨((good_update hD hσ).1 h1).1, (hP _ _ hσ).1 h2⟩

/-- Comparison in one cell, transported to the tuples. -/
lemma cell_compare (hD : D ⊆ Evs S) (b : ι) {P : (ι → Perm (Fin N × Fin 2)) → Prop}
    (hP : ∀ τ, ∀ σ ∈ mOn (S b), P (Function.update τ b σ) ↔ P τ) (R R' : Perm (Fin N × Fin 2) → Prop) {r : ℝ}
    (h : ∀ τ ∈ Om S, G0 D b τ → P τ →
      ((Fl (avB (S b) (Bl D τ b)) R).card : ℝ) ≤ r * (Fl (avB (S b) (Bl D τ b)) R').card) :
    ((Fl (Om S) fun τ => (Good D τ ∧ P τ) ∧ R (τ b)).card : ℝ) ≤
      r * (Fl (Om S) fun τ => (Good D τ ∧ P τ) ∧ R' (τ b)).card := by
  refine fiber_le' (b := b) (P := fun τ => (Good D τ ∧ P τ) ∧ R (τ b))
    (Q := fun τ => (Good D τ ∧ P τ) ∧ R' (τ b)) fun τ hτ => ?_
  by_cases hg : G0 D b τ ∧ P τ
  · have e1 := fibre_eq hD b hP R hg
    have e2 := fibre_eq hD b hP R' hg
    rw [e1, e2]
    exact h τ hτ hg.1 hg.2
  · have e1 := fibre_empty hD b hP R hg
    have e2 := fibre_empty hD b hP R' hg
    rw [e1, e2]; simp

/-- Union bound for the blocked edges. -/
lemma card_split' {β γ : Type*} (X : Finset β) (p : β → Prop) (s : Finset γ) (r : γ → β → Prop)
    (h : ∀ z ∈ X, p z → ∃ c ∈ s, r c z) :
    (X.card : ℝ) ≤ (Fl X fun z => ¬p z).card + ∑ c ∈ s, ((Fl X (r c)).card : ℝ) := by
  have h1 : X ⊆ (Fl X fun z => ¬p z) ∪ s.biUnion fun c => Fl X (r c) := by
    intro z hz
    rw [mem_union, mem_Fl, mem_biUnion]
    by_cases hp : p z
    · obtain ⟨c, hc, hr⟩ := h z hz hp
      exact Or.inr ⟨c, hc, mem_Fl.2 ⟨hz, hr⟩⟩
    · exact Or.inl ⟨hz, hp⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := h2.trans (Nat.add_le_add_left card_biUnion_le _)
  exact_mod_cast h3

section main

variable (hm : ∀ c, 8 * (dl ι + 1) + 8 ≤ (S c).card)
include hm

lemma cell_lower (hD : D ⊆ Evs S) (b : ι) {x y : Fin N × Fin 2} (hxy : x ≠ y) (hx : x ∈ S b) (hy : y ∈ S b)
    {P : (ι → Perm (Fin N × Fin 2)) → Prop} (hP : ∀ τ, ∀ σ ∈ mOn (S b), P (Function.update τ b σ) ↔ P τ) :
    lo (dl ι) (S b).card * (Fl (Om S) fun τ => (Good D τ ∧ P τ) ∧ ¬Bl D τ b x y).card ≤
      ((Fl (Om S) fun τ => (Good D τ ∧ P τ) ∧ τ b x = y).card : ℝ) := by
  have h0 := lo_nonneg (l := dl ι) (m := (S b).card) (by have := hm b; omega)
  rcases h0.lt_or_eq with hpos | hz
  swap
  · rw [← hz, zero_mul]; exact Nat.cast_nonneg _
  have h := cell_compare (r := (lo (dl ι) (S b).card)⁻¹) hD b (P := fun τ => P τ ∧ ¬Bl D τ b x y)
    (fun τ σ hσ => by rw [hP τ σ hσ, bl_update hD]) (fun _ => True) (fun σ => σ x = y) (fun τ hτ _ hg => by
      rw [← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm]
      have e := edge_lower (S := S b) (B := Bl D τ b) (l := dl ι) (bl_symm τ b)
        (fun v => by rw [Fl_eq]; have := bl_deg hD hτ b (S b) v; rwa [Fl_eq] at this)
        (by have := hm b; omega) hxy hx hy hg.2
      rw [Fl_eq] at e
      have e2 : Fl (avB (S b) (Bl D τ b)) (fun _ => True) = avB (S b) (Bl D τ b) := by
        ext; rw [mem_Fl]; simp
      rw [e2]; exact e)
  rw [← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm] at h
  have e1 : (Fl (Om S) fun τ => (Good D τ ∧ P τ ∧ ¬Bl D τ b x y) ∧ True) =
      Fl (Om S) fun τ => (Good D τ ∧ P τ) ∧ ¬Bl D τ b x y := Fl_congr fun _ _ => by tauto
  rw [e1] at h
  exact h.trans (Fl_mono fun _ _ => by tauto)

variable {μ : ℝ} (hμ0 : 0 < μ) (hμS : ∀ c, μ + 8 ≤ (S c).card)
include hμ0 hμS

lemma cell_upper (hD : D ⊆ Evs S) (b : ι) {x y : Fin N × Fin 2} (hxy : x ≠ y)
    {P : (ι → Perm (Fin N × Fin 2)) → Prop} (hP : ∀ τ, ∀ σ ∈ mOn (S b), P (Function.update τ b σ) ↔ P τ) :
    ((Fl (Om S) fun τ => (Good D τ ∧ P τ) ∧ τ b x = y).card : ℝ) ≤
      2 / μ * (Fl (Om S) fun τ => Good D τ ∧ P τ).card := by
  have h := cell_compare (r := 2 / μ) hD b hP (fun σ => σ x = y) (fun _ => True) (fun τ hτ _ hg => by
      have e := edge_upper (S := S b) (B := Bl D τ b) (l := dl ι) (bl_symm τ b)
        (fun v => by rw [Fl_eq]; have := bl_deg hD hτ b (S b) v; rwa [Fl_eq] at this)
        (by have := hm b; omega) hμ0 (by have := hμS b; linarith) hxy
      rw [Fl_eq] at e
      have e2 : Fl (avB (S b) (Bl D τ b)) (fun _ => True) = avB (S b) (Bl D τ b) := by
        ext; rw [mem_Fl]; simp
      rw [e2]; exact e)
  have e1 : (Fl (Om S) fun τ => (Good D τ ∧ P τ) ∧ True) =
      Fl (Om S) fun τ => Good D τ ∧ P τ := Fl_congr fun _ _ => by tauto
  rwa [e1] at h

/-- The same bound for a second edge in a cell where a first edge is prescribed. -/
lemma cell_upper2 (hD : D ⊆ Evs S) (b : ι) {x y z w : Fin N × Fin 2} (hxy : x ≠ y) (hzw : z ≠ w)
    (h1 : ¬(z = x ∧ w = y)) (h2 : ¬(z = y ∧ w = x)) :
    ((Fl (Om S) fun τ => (Good D τ ∧ τ b x = y) ∧ τ b z = w).card : ℝ) ≤
      2 / μ * (Fl (Om S) fun τ => Good D τ ∧ τ b x = y).card := by
  have h := cell_compare (r := 2 / μ) hD b (P := fun _ => True) (fun _ _ _ => Iff.rfl) (fun σ => σ x = y ∧ σ z = w)
    (fun σ => σ x = y) (fun τ hτ _ hg => by
      have e := pair_upper (S := S b) (B := Bl D τ b) (l := dl ι) (bl_symm τ b) (bl_irrefl hD τ b)
        (fun v => by rw [Fl_eq]; have := bl_deg hD hτ b (S b) v; rwa [Fl_eq] at this)
        (by have := hm b; omega) hμ0 (by have := hμS b; linarith) hxy hzw h1 h2
      rwa [Fl_eq, Fl_eq] at e)
  have e1 : (Fl (Om S) fun τ => (Good D τ ∧ True) ∧ (τ b x = y ∧ τ b z = w)) =
      Fl (Om S) fun τ => (Good D τ ∧ τ b x = y) ∧ τ b z = w := Fl_congr fun _ _ => by tauto
  have e2 : (Fl (Om S) fun τ => (Good D τ ∧ True) ∧ τ b x = y) =
      Fl (Om S) fun τ => Good D τ ∧ τ b x = y := Fl_congr fun _ _ => by tauto
  rwa [e1, e2] at h

/-- One step: the probability of the next coincidence, given that the previous events did not occur. -/
lemma step (hμK : 8 * (Fintype.card ι : ℝ) ≤ μ) (hD : D ⊆ Evs S) {p q : LE ι N} (ht : (p, q) ∈ Evs S) (htD : (p, q) ∉ D) :
    lo (dl ι) (S p.1).card * lo (dl ι) (S q.1).card * (1 - 8 * Fintype.card ι / μ) ^ 2 * (Fl (Om S) (Good D)).card ≤
      ((Fl (Om S) fun τ => Good D τ ∧ On τ p ∧ On τ q).card : ℝ) := by
  obtain ⟨hlt, hor, ⟨e1, e2⟩, ⟨hpx, hpy⟩, hqx, hqy⟩ := mem_Evs.1 ht
  dsimp only at hlt hor e1 e2 hpx hpy hqx hqy
  have hor' : q.2.1.1 < q.2.2.1 := by rw [e1, e2]; exact hor
  have hpne : p.2.1 ≠ p.2.2 := fun h => hor.ne (congrArg Prod.fst h)
  have hqne : q.2.1 ≠ q.2.2 := fun h => hor'.ne (congrArg Prod.fst h)
  have hθ : 0 ≤ 1 - 8 * (Fintype.card ι : ℝ) / μ := by
    rw [sub_nonneg, div_le_one hμ0]; exact hμK
  set θ := 1 - 8 * (Fintype.card ι : ℝ) / μ with hθdef
  set X0 := Fl (Om S) (Good D) with hX0
  set Y1 := Fl (Om S) fun τ => Good D τ ∧ On τ q with hY1
  have eX : (Fl (Om S) fun τ => Good D τ ∧ True) = X0 := Fl_congr fun _ _ => by tauto
  have hidx : ∀ s : Finset (ι × Fin 2 × Fin 2), (s.card : ℝ) ≤ 4 * Fintype.card ι := by
    intro s
    have : s.card ≤ 4 * Fintype.card ι := by
      refine (card_le_univ s).trans (le_of_eq ?_)
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring
    exact_mod_cast this
  have hsumle : ∀ (s : Finset (ι × Fin 2 × Fin 2)) (f : ι × Fin 2 × Fin 2 → ℝ) (y : ℝ), 0 ≤ y →
      (∀ z ∈ s, f z ≤ 2 / μ * y) → ∑ z ∈ s, f z ≤ 8 * Fintype.card ι / μ * y := by
    intro s f y hy hf
    refine (sum_le_sum hf).trans ?_
    rw [sum_const, nsmul_eq_mul]
    calc (s.card : ℝ) * (2 / μ * y) ≤ 4 * Fintype.card ι * (2 / μ * y) :=
          mul_le_mul_of_nonneg_right (hidx s) (by positivity)
      _ = _ := by ring
  -- the edge `q`
  have s1 : lo (dl ι) (S q.1).card * θ * X0.card ≤ (Y1.card : ℝ) := by
    have l := cell_lower hm hD q.1 hqne hqx hqy (P := fun _ => True) (fun _ _ _ => Iff.rfl)
    have hsp := card_split' X0 (fun τ => Bl D τ q.1 q.2.1 q.2.2)
      (univ.filter fun z : ι × Fin 2 × Fin 2 => z.1 ≠ q.1)
      (fun z τ => τ z.1 (q.2.1.1, z.2.1) = (q.2.2.1, z.2.2)) (fun τ _ hb => by
        obtain ⟨r, h1, h2, h3, h4, _⟩ := bl_oriented hD hor' hb
        refine ⟨(r.1, r.2.1.2, r.2.2.2), mem_filter.2 ⟨mem_univ _, h1⟩, ?_⟩
        dsimp only
        rw [← h3, ← h4]; exact h2)
    have hu := hsumle (univ.filter fun z : ι × Fin 2 × Fin 2 => z.1 ≠ q.1)
      (fun z => ((Fl X0 fun τ => τ z.1 (q.2.1.1, z.2.1) = (q.2.2.1, z.2.2)).card : ℝ)) X0.card (Nat.cast_nonneg _)
      (fun z _ => by
        have := cell_upper hm hμ0 hμS hD z.1 (x := (q.2.1.1, z.2.1)) (y := (q.2.2.1, z.2.2))
          (fun h => hor'.ne (Prod.mk.inj h).1) (P := fun _ => True) (fun _ _ _ => Iff.rfl)
        rw [eX] at this
        refine le_trans ?_ this
        rw [hX0, Fl_Fl]
        exact Fl_mono fun _ _ => by tauto)
    have h1 : θ * X0.card ≤ ((Fl X0 fun τ => ¬Bl D τ q.1 q.2.1 q.2.2).card : ℝ) := by
      rw [hθdef, sub_mul, one_mul]; linarith
    have h2 : (Fl X0 fun τ => ¬Bl D τ q.1 q.2.1 q.2.2) =
        Fl (Om S) fun τ => (Good D τ ∧ True) ∧ ¬Bl D τ q.1 q.2.1 q.2.2 := by
      rw [hX0, Fl_Fl]; exact Fl_congr fun _ _ => by tauto
    rw [h2] at h1
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1 (lo_nonneg (by have := hm q.1; omega))).trans (l.trans ?_)
    exact Fl_mono fun τ _ h => ⟨h.1.1, h.2⟩
  -- the edge `p`
  have s2 : lo (dl ι) (S p.1).card * θ * Y1.card ≤
      ((Fl (Om S) fun τ => Good D τ ∧ On τ p ∧ On τ q).card : ℝ) := by
    have inv : ∀ b, q.1 ≠ b → ∀ τ, ∀ σ ∈ mOn (S b), On (Function.update τ b σ) q ↔ On τ q :=
      fun b hb τ σ _ => on_update_ne hb
    have l := cell_lower hm hD p.1 hpne hpx hpy (P := fun τ => On τ q) (inv p.1 hlt.ne')
    have hsp := card_split' Y1 (fun τ => Bl D τ p.1 p.2.1 p.2.2)
      (univ.filter fun z : ι × Fin 2 × Fin 2 => z.1 ≠ p.1 ∧ (z.1, ((p.2.1.1, z.2.1), (p.2.2.1, z.2.2))) ≠ q)
      (fun z τ => τ z.1 (p.2.1.1, z.2.1) = (p.2.2.1, z.2.2)) (fun τ _ hb => by
        obtain ⟨r, h1, h2, h3, h4, h5⟩ := bl_oriented hD hor hb
        have er : (r.1, ((p.2.1.1, r.2.1.2), (p.2.2.1, r.2.2.2))) = r := by rw [← h3, ← h4]
        refine ⟨(r.1, r.2.1.2, r.2.2.2), mem_filter.2 ⟨mem_univ _, h1, ?_⟩, ?_⟩
        · dsimp only
          rw [er]
          rintro rfl
          rcases h5 with h5 | h5
          · exact htD h5
          · exact absurd (mem_Evs.1 (hD h5)).1 hlt.not_gt
        · dsimp only
          rw [← h3, ← h4]; exact h2)
    have hu := hsumle
      (univ.filter fun z : ι × Fin 2 × Fin 2 => z.1 ≠ p.1 ∧ (z.1, ((p.2.1.1, z.2.1), (p.2.2.1, z.2.2))) ≠ q)
      (fun z => ((Fl Y1 fun τ => τ z.1 (p.2.1.1, z.2.1) = (p.2.2.1, z.2.2)).card : ℝ)) Y1.card (Nat.cast_nonneg _)
      (fun z hz => by
        have hz' := (mem_filter.1 hz).2.2
        rw [hY1, Fl_Fl]
        by_cases hc : q.1 = z.1
        · have := cell_upper2 hm hμ0 hμS hD q.1 (x := q.2.1) (y := q.2.2) (z := (p.2.1.1, z.2.1))
            (w := (p.2.2.1, z.2.2)) hqne (fun h => hor.ne (Prod.mk.inj h).1)
            (fun h => hz' (Prod.ext hc.symm (Prod.ext h.1 h.2)))
            (fun h => by
              have h1 := congrArg Prod.fst h.1
              dsimp only at h1
              rw [e2] at h1
              exact hor.ne h1)
          rw [← hc]
          exact this
        · exact cell_upper hm hμ0 hμS hD z.1 (x := (p.2.1.1, z.2.1)) (y := (p.2.2.1, z.2.2))
            (fun h => hor.ne (Prod.mk.inj h).1) (P := fun τ => On τ q) (inv z.1 hc))
    have h1 : θ * Y1.card ≤ ((Fl Y1 fun τ => ¬Bl D τ p.1 p.2.1 p.2.2).card : ℝ) := by
      rw [hθdef, sub_mul, one_mul]; linarith
    rw [hY1, Fl_Fl, ← hY1] at h1
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1 (lo_nonneg (by have := hm p.1; omega))).trans (l.trans ?_)
    exact Fl_mono fun τ _ h => ⟨h.1.1, h.2, h.1.2⟩
  refine le_trans ?_ s2
  have := mul_le_mul_of_nonneg_left s1 (mul_nonneg (lo_nonneg (l := dl ι) (m := (S p.1).card) (by have := hm p.1; omega)) hθ)
  refine le_trans (le_of_eq ?_) this
  ring

/-- Coincidences excluded one at a time. -/
lemma card_good_le (hμK : 8 * (Fintype.card ι : ℝ) ≤ μ) (D : Finset (LE ι N × LE ι N)) (hD : D ⊆ Evs S) :
    ((Fl (Om S) (Good D)).card : ℝ) ≤ Real.exp (-∑ t ∈ D,
        lo (dl ι) (S t.1.1).card * lo (dl ι) (S t.2.1).card * (1 - 8 * Fintype.card ι / μ) ^ 2) *
      (Fl (Om S) (Good (∅ : Finset (LE ι N × LE ι N)))).card := by
  induction D using Finset.induction with
  | empty => simp
  | insert t D htD ih =>
    obtain ⟨htE, hDE⟩ := insert_subset_iff.1 hD
    specialize ih hDE
    obtain ⟨p, q⟩ := t
    have s := step hm hμ0 hμS hμK hDE htE htD
    have hsplit : (Fl (Om S) (Good (insert (p, q) D))).card + (Fl (Om S) fun τ => Good D τ ∧ On τ p ∧ On τ q).card =
        (Fl (Om S) (Good D)).card := by
      have h1 : Fl (Om S) (Good (insert (p, q) D)) = (Fl (Om S) (Good D)).filter fun τ => ¬(On τ p ∧ On τ q) := by
        ext τ
        rw [mem_filter, mem_Fl, mem_Fl]
        unfold Good
        rw [forall_mem_insert]
        tauto
      have h2 : (Fl (Om S) fun τ => Good D τ ∧ On τ p ∧ On τ q) =
          (Fl (Om S) (Good D)).filter fun τ => On τ p ∧ On τ q := by
        ext τ
        rw [mem_filter, mem_Fl, mem_Fl, and_assoc]
      rw [h1, h2, add_comm]
      exact card_filter_add_card_filter_not (s := Fl (Om S) (Good D)) (fun τ => On τ p ∧ On τ q)
    have hR : ((Fl (Om S) (Good (insert (p, q) D))).card : ℝ) = (Fl (Om S) (Good D)).card
        - (Fl (Om S) fun τ => Good D τ ∧ On τ p ∧ On τ q).card := by
      rw [← hsplit]; push_cast; ring
    rw [sum_insert htD, neg_add, Real.exp_add, mul_assoc, hR]
    dsimp only
    set r := lo (dl ι) (S p.1).card * lo (dl ι) (S q.1).card * (1 - 8 * (Fintype.card ι : ℝ) / μ) ^ 2 with hr
    have h2 : 1 - r ≤ Real.exp (-r) := by
      have := Real.add_one_le_exp (-r); linarith
    have hX : (0 : ℝ) ≤ (Fl (Om S) (Good D)).card := Nat.cast_nonneg _
    calc ((Fl (Om S) (Good D)).card : ℝ) - (Fl (Om S) fun τ => Good D τ ∧ On τ p ∧ On τ q).card
        ≤ (1 - r) * (Fl (Om S) (Good D)).card := by rw [sub_mul, one_mul]; linarith
      _ ≤ Real.exp (-r) * (Fl (Om S) (Good D)).card := mul_le_mul_of_nonneg_right h2 hX
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

omit hμ0 hμS in
/-- The loops. -/
lemma card_loop_le : ((Fl (Om S) (Good (∅ : Finset (LE ι N × LE ι N)))).card : ℝ) ≤
    (∏ c, Real.exp (-(((Two (S c)).card : ℝ) / (S c).card) + 20 / (S c).card)) * (Om S).card := by
  have e : Fl (Om S) (Good (∅ : Finset (LE ι N × LE ι N))) = Fintype.piFinset fun c => Fl (mOn (S c)) fun σ => ∀ x, ¬lpB x (σ x) := by
    ext τ
    rw [mem_Fl, mem_Om, Fintype.mem_piFinset]
    simp only [mem_Fl, Good, notMem_empty, false_imp_iff, implies_true, and_true]
    exact forall_and.symm
  rw [e, Fintype.card_piFinset]
  unfold Om
  rw [Fintype.card_piFinset]
  push_cast
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun c _ => ?_
  set E : Finset (Sym2 (Fin N × Fin 2)) := (Two (S c)).image fun v => s((v, 0), (v, 1)) with hE
  have mE : ∀ x y : Fin N × Fin 2, s(x, y) ∈ E → x ≠ y ∧ x.1 = y.1 ∧ x ∈ S c ∧ y ∈ S c := by
    intro x y h
    obtain ⟨v, hv, h⟩ := mem_image.1 h
    have hv := (mem_filter.1 hv).2
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp, rfl, hv.1, hv.2⟩
    · exact ⟨by simp, rfl, hv.2, hv.1⟩
  have hcE : E.card = (Two (S c)).card := by
    refine card_image_of_injective _ fun a b h => ?_
    rcases Sym2.eq_iff.1 h with h | h
    · exact (Prod.mk.inj h.1).1
    · exact (Prod.mk.inj h.1).1
  have flip : ∀ a b : Fin 2, a ≠ b → b = a + 1 := by decide
  have est := (avoid_estimate (S := S c) (l := 1) E
    (fun e he => by
      induction e using Sym2.ind with
      | _ x y => exact fun h => (mE x y he).1 h)
    (fun e he => by
      induction e using Sym2.ind with
      | _ x y =>
        intro v hv
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        exacts [(mE _ _ he).2.2.1, (mE _ _ he).2.2.2])
    (fun v => by
      refine (card_le_card (t := {(v.1, v.2 + 1)}) fun w hw => ?_).trans (card_singleton _).le
      obtain ⟨h1, h2, _⟩ := mE v w (mem_filter.1 hw).2
      rw [mem_singleton]
      exact Prod.ext h2.symm (flip _ _ fun h => h1 (Prod.ext h2 h)))
    (by have := hm c; omega)).2
  have e2 : Fl (mOn (S c)) (fun σ => ∀ x, ¬lpB x (σ x)) = avE (S c) E := by
    ext σ
    unfold avE
    rw [mem_Fl, mem_avB]
    refine and_congr_right fun hσ => forall_congr' fun x => not_congr ?_
    constructor
    · intro h
      obtain ⟨hx, hy⟩ := edge_mem hσ h.1 rfl
      refine mem_image.2 ⟨x.1, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · have h3 : x.2 ≠ (σ x).2 := fun h' => h.1 (Prod.ext h.2 h')
        have hx' : (x.1, x.2) ∈ S c := hx
        have hy' : (x.1, (σ x).2) ∈ S c := by rw [h.2]; exact hy
        have fin2' : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        rcases fin2' x.2 with a | a <;> rcases fin2' (σ x).2 with b | b <;> rw [a] at hx' <;> rw [b] at hy'
        · exact absurd (a.trans b.symm) h3
        · exact ⟨hx', hy'⟩
        · exact ⟨hy', hx'⟩
        · exact absurd (a.trans b.symm) h3
      · have h3 : x.2 ≠ (σ x).2 := fun h' => h.1 (Prod.ext h.2 h')
        have fin2' : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        rcases fin2' x.2 with a | a <;> rcases fin2' (σ x).2 with b | b
        · exact absurd (a.trans b.symm) h3
        · exact Sym2.eq_iff.2 (Or.inl ⟨Prod.ext rfl a.symm, Prod.ext h.2 b.symm⟩)
        · exact Sym2.eq_iff.2 (Or.inr ⟨Prod.ext h.2 b.symm, Prod.ext rfl a.symm⟩)
        · exact absurd (a.trans b.symm) h3
    · intro h
      exact ⟨(mE _ _ h).1, (mE _ _ h).2.1⟩
  rw [e2]
  refine est.trans (le_of_eq ?_)
  rw [hcE]
  norm_num

/-- The double edges, cell by cell. -/
lemma card_dbl_le (hD : D ⊆ Evs S) (T : Finset ι)
    (hq : ∀ c, 0 ≤ 1 - qD (dl ι) (Two (S c)).card (S c).card μ) :
    ((Fl (Om S) fun τ => Good D τ ∧ ∀ c ∈ T, NoDbl (S c) (τ c)).card : ℝ) ≤
      (∏ c ∈ T, (1 - qD (dl ι) (Two (S c)).card (S c).card μ)) * (Fl (Om S) (Good D)).card := by
  induction T using Finset.induction with
  | empty =>
    have : (Fl (Om S) fun τ => Good D τ ∧ ∀ c ∈ (∅ : Finset ι), NoDbl (S c) (τ c)) = Fl (Om S) (Good D) :=
      Fl_congr fun _ _ => by simp
    rw [this]; simp
  | insert b T hb ih =>
    have h := cell_compare (r := 1 - qD (dl ι) (Two (S b)).card (S b).card μ) hD b
      (P := fun τ => ∀ c ∈ T, NoDbl (S c) (τ c)) (fun τ σ _ => by
        refine forall_congr' fun c => forall_congr' fun hc => ?_
        have hcb : c ≠ b := by rintro rfl; exact hb hc
        rw [Function.update_of_ne hcb]) (NoDbl (S b)) (fun _ => True) (fun τ hτ _ _ => by
          have e := no_double (S := S b) (B := Bl D τ b) (l := dl ι) (bl_symm τ b) (bl_irrefl hD τ b)
            (fun v => by rw [Fl_eq]; have := bl_deg hD hτ b (S b) v; rwa [Fl_eq] at this) (hm b) hμ0 (hμS b)
          rw [Fl_eq] at e
          have e2 : Fl (avB (S b) (Bl D τ b)) (fun _ => True) = avB (S b) (Bl D τ b) := by
            ext; rw [mem_Fl]; simp
          rw [e2]; exact e)
    have e1 : (Fl (Om S) fun τ => Good D τ ∧ ∀ c ∈ insert b T, NoDbl (S c) (τ c)) =
        Fl (Om S) fun τ => (Good D τ ∧ ∀ c ∈ T, NoDbl (S c) (τ c)) ∧ NoDbl (S b) (τ b) :=
      Fl_congr fun τ _ => by rw [forall_mem_insert]; tauto
    have e2 : (Fl (Om S) fun τ => (Good D τ ∧ ∀ c ∈ T, NoDbl (S c) (τ c)) ∧ True) =
        Fl (Om S) fun τ => Good D τ ∧ ∀ c ∈ T, NoDbl (S c) (τ c) := Fl_congr fun _ _ => by tauto
    rw [e2] at h
    rw [e1, prod_insert hb, mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left ih (hq b))

/-- **Upper bound.** The tuples of matchings without loop, common edge or double edge. -/
theorem cells_le (hμK : 8 * (Fintype.card ι : ℝ) ≤ μ)
    (hq : ∀ c, 0 ≤ 1 - qD (dl ι) (Two (S c)).card (S c).card μ) :
    ((Fl (Om S) fun τ => Good (Evs S) τ ∧ ∀ c, NoDbl (S c) (τ c)).card : ℝ) ≤
      (∏ c, (1 - qD (dl ι) (Two (S c)).card (S c).card μ)) *
        (Real.exp (-∑ t ∈ Evs S,
          lo (dl ι) (S t.1.1).card * lo (dl ι) (S t.2.1).card * (1 - 8 * Fintype.card ι / μ) ^ 2) *
          ((∏ c, Real.exp (-(((Two (S c)).card : ℝ) / (S c).card) + 20 / (S c).card)) * (Om S).card)) := by
  have h1 := card_dbl_le hm hμ0 hμS (D := Evs S) Finset.Subset.rfl univ hq
  have h2 := card_good_le hm hμ0 hμS hμK (Evs S) Finset.Subset.rfl
  have h3 := card_loop_le hm
  have e : (Fl (Om S) fun τ => Good (Evs S) τ ∧ ∀ c ∈ (univ : Finset ι), NoDbl (S c) (τ c)) =
      Fl (Om S) fun τ => Good (Evs S) τ ∧ ∀ c, NoDbl (S c) (τ c) := Fl_congr fun _ _ => by simp
  rw [e] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)) ?_)
  exact prod_nonneg fun c _ => hq c

end main

end

end TwoFactorizations.Cell
