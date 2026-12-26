module

public import Groups.Defs

/-!
# Lists of rectangles with formal rows and columns, as objects

`Lst R K`: a list on `R × K` with its own formal rows and columns. `Makes E Zp Zn`: a clean sublist has the sum `E`, and uses a
place of `R × K` positively only if `Zp`, negatively only if `Zn`; `Gz E`: only where `E = 1`, resp. `E = -1`.
`Lst.img`: change of names; `Lst.glue`: union of lists with private formal names; `Lst.assoc`: some rows and columns become formal.
-/

@[expose] public section

namespace Groups.Lists

open Finset

/-! ## Change of names -/

section Map

variable {R₁ K₁ R₂ K₂ : Type} [DecidableEq R₁] [DecidableEq K₁] [DecidableEq R₂] [DecidableEq K₂]

def mapR (φ : R₁ → R₂) (ψ : K₁ → K₂) (r : Rect R₁ K₁) : Rect R₂ K₂ := ((φ r.1.1, ψ r.1.2), (φ r.2.1, ψ r.2.2))

variable {φ : R₁ → R₂} {ψ : K₁ → K₂}

lemma mapR_inj (hφ : Function.Injective φ) (hψ : Function.Injective ψ) : Function.Injective (mapR φ ψ) := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
  simp only [mapR, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  rw [hφ h1, hψ h2, hφ h3, hψ h4]

lemma mapR_ok (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {r : Rect R₁ K₁} (h : r.Ok) : (mapR φ ψ r).Ok :=
  ⟨hφ.ne h.1, hψ.ne h.2⟩

lemma mapR_pos (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {r : Rect R₁ K₁} {p : R₂ × K₂}
    (h : (mapR φ ψ r).Pos p) : ∃ q, p = (φ q.1, ψ q.2) ∧ r.Pos q := by
  rcases h with rfl | rfl
  exacts [⟨r.1, rfl, Or.inl rfl⟩, ⟨r.2, rfl, Or.inr rfl⟩]

lemma mapR_neg (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {r : Rect R₁ K₁} {p : R₂ × K₂}
    (h : (mapR φ ψ r).Neg p) : ∃ q, p = (φ q.1, ψ q.2) ∧ r.Neg q := by
  rcases h with rfl | rfl
  exacts [⟨(r.1.1, r.2.2), rfl, Or.inl rfl⟩, ⟨(r.2.1, r.1.2), rfl, Or.inr rfl⟩]

lemma pair_inj (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {q q' : R₁ × K₁}
    (h : (φ q.1, ψ q.2) = (φ q'.1, ψ q'.2)) : q = q' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (hφ h1) (hψ h2)

lemma mapR_ent (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (r : Rect R₁ K₁) (q : R₁ × K₁) :
    (mapR φ ψ r).ent (φ q.1, ψ q.2) = r.ent q := by
  simp only [Rect.ent, mapR, hφ.eq_iff, hψ.eq_iff]

lemma mapR_ent_zero (r : Rect R₁ K₁) {p : R₂ × K₂} (h : ∀ q : R₁ × K₁, p ≠ (φ q.1, ψ q.2)) : (mapR φ ψ r).ent p = 0 := by
  obtain ⟨i, x⟩ := p
  by_cases hi : ∃ a, i = φ a
  · obtain ⟨a, rfl⟩ := hi
    have hx : ∀ b, x ≠ ψ b := fun b e => h (a, b) (by rw [e])
    simp [Rect.ent, mapR, hx]
  · have hi : ∀ a, i ≠ φ a := fun a e => hi ⟨a, e⟩
    simp [Rect.ent, mapR, hi]

variable (φ ψ)

/-- The list with new names. -/
def mapL (l : Finset (Rect R₁ K₁)) : Finset (Rect R₂ K₂) := l.image (mapR φ ψ)

variable {φ ψ}

lemma uses_mapL (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (l : Finset (Rect R₁ K₁)) (q : R₁ × K₁) :
    uses (mapL φ ψ l) (φ q.1, ψ q.2) ≤ uses l q := by
  refine (card_le_card fun ρ h => ?_).trans (card_image_le (f := mapR φ ψ))
  obtain ⟨h1, h2⟩ := mem_filter.1 h
  obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
  refine mem_image_of_mem _ (mem_filter.2 ⟨hr, ?_⟩)
  rcases h2 with h2 | h2
  · obtain ⟨q', e, h3⟩ := mapR_pos hφ hψ h2
    rw [pair_inj hφ hψ e]; exact Or.inl h3
  · obtain ⟨q', e, h3⟩ := mapR_neg hφ hψ h2
    rw [pair_inj hφ hψ e]; exact Or.inr h3

lemma uses_mapL_zero (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (l : Finset (Rect R₁ K₁)) {p : R₂ × K₂}
    (h : ∀ q : R₁ × K₁, p ≠ (φ q.1, ψ q.2)) : uses (mapL φ ψ l) p = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun ρ hρ hc => ?_)
  obtain ⟨r, hr, rfl⟩ := mem_image.1 hρ
  rcases hc with hc | hc
  · obtain ⟨q, e, -⟩ := mapR_pos hφ hψ hc; exact h q e
  · obtain ⟨q, e, -⟩ := mapR_neg hφ hψ hc; exact h q e

lemma rowUses_mapL (hφ : Function.Injective φ) (l : Finset (Rect R₁ K₁)) (a : R₁) :
    rowUses (mapL φ ψ l) (φ a) ≤ rowUses l a := by
  refine (card_le_card fun ρ h => ?_).trans (card_image_le (f := mapR φ ψ))
  obtain ⟨h1, h2⟩ := mem_filter.1 h
  obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
  exact mem_image_of_mem _ (mem_filter.2 ⟨hr, h2.imp (fun e => hφ e) fun e => hφ e⟩)

lemma rowUses_mapL_zero (l : Finset (Rect R₁ K₁)) {i : R₂} (h : ∀ a, i ≠ φ a) : rowUses (mapL φ ψ l) i = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun ρ hρ hc => ?_)
  obtain ⟨r, hr, rfl⟩ := mem_image.1 hρ
  rcases hc with hc | hc
  exacts [h _ hc.symm, h _ hc.symm]

lemma colUses_mapL (hψ : Function.Injective ψ) (l : Finset (Rect R₁ K₁)) (b : K₁) :
    colUses (mapL φ ψ l) (ψ b) ≤ colUses l b := by
  refine (card_le_card fun ρ h => ?_).trans (card_image_le (f := mapR φ ψ))
  obtain ⟨h1, h2⟩ := mem_filter.1 h
  obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
  exact mem_image_of_mem _ (mem_filter.2 ⟨hr, h2.imp (fun e => hψ e) fun e => hψ e⟩)

lemma colUses_mapL_zero (l : Finset (Rect R₁ K₁)) {x : K₂} (h : ∀ b, x ≠ ψ b) : colUses (mapL φ ψ l) x = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun ρ hρ hc => ?_)
  obtain ⟨r, hr, rfl⟩ := mem_image.1 hρ
  rcases hc with hc | hc
  exacts [h _ hc.symm, h _ hc.symm]

/-- The sum of a list with new names. -/
lemma sum_mapL (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (S : Finset (Rect R₁ K₁)) (p : R₂ × K₂) :
    ∑ ρ ∈ mapL φ ψ S, ρ.ent p = ∑ r ∈ S, (mapR φ ψ r).ent p := sum_image fun _ _ _ _ h => mapR_inj hφ hψ h

lemma clean_mapL (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {S : Finset (Rect R₁ K₁)} (h : Clean S) :
    Clean (mapL φ ψ S) := by
  intro p
  constructor <;> refine card_le_one.2 fun ρ h1 ρ' h2 => ?_ <;>
    obtain ⟨h1, s1⟩ := mem_filter.1 h1 <;> obtain ⟨h2, s2⟩ := mem_filter.1 h2 <;>
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h1 <;> obtain ⟨r', hr', rfl⟩ := mem_image.1 h2
  · obtain ⟨q, rfl, t1⟩ := mapR_pos hφ hψ s1
    obtain ⟨q', e, t2⟩ := mapR_pos hφ hψ s2
    rw [← pair_inj hφ hψ e] at t2
    rw [card_le_one.1 (h q).1 r (mem_filter.2 ⟨hr, t1⟩) r' (mem_filter.2 ⟨hr', t2⟩)]
  · obtain ⟨q, rfl, t1⟩ := mapR_neg hφ hψ s1
    obtain ⟨q', e, t2⟩ := mapR_neg hφ hψ s2
    rw [← pair_inj hφ hψ e] at t2
    rw [card_le_one.1 (h q).2 r (mem_filter.2 ⟨hr, t1⟩) r' (mem_filter.2 ⟨hr', t2⟩)]

end Map

/-! ## Lists as objects -/

/-- A list on `R × K` with formal rows `F` and formal columns `Y`. -/
structure Lst (R K : Type) [DecidableEq R] [DecidableEq K] where
  F : Type
  Y : Type
  [fF : Fintype F]
  [fY : Fintype Y]
  [dF : DecidableEq F]
  [dY : DecidableEq Y]
  l : Finset (Rect (R ⊕ F) (K ⊕ Y))
  ok : ∀ r ∈ l, r.Ok

attribute [instance] Lst.fF Lst.fY Lst.dF Lst.dY

namespace Lst

variable {R K : Type} [DecidableEq R] [DecidableEq K]

/-- A clean sublist has the sum `E`; the places of `R × K` are used positively only where `Zp`, negatively only where `Zn`. -/
def Makes (L : Lst R K) (E : R × K → ℤ) (Zp Zn : R × K → Prop) : Prop :=
  ∃ S ⊆ L.l, Clean S ∧ (∀ p, ∑ r ∈ S, r.ent p = ext E p) ∧
    ∀ r ∈ S, ∀ i x, (r.Pos (.inl i, .inl x) → Zp (i, x)) ∧ (r.Neg (.inl i, .inl x) → Zn (i, x))

/-- The places with the value `0` are not used. -/
def Gz (L : Lst R K) (E : R × K → ℤ) : Prop := L.Makes E (fun p => E p = 1) fun p => E p = -1

/-- The signs allowed on `R × K`. -/
def Sg (L : Lst R K) (Ap Am : R × K → Prop) : Prop :=
  ∀ r ∈ L.l, ∀ i x, (r.Pos (.inl i, .inl x) → Ap (i, x)) ∧ (r.Neg (.inl i, .inl x) → Am (i, x))

/-- Bounds: `u` for the places with a formal row or column, `υ`, `ρ`, `χ` for the places, rows, columns of `R × K`, `B` for the
formal rows and columns, `N` for the number of rectangles. -/
structure Bd (L : Lst R K) (u : ℝ) (υ : R × K → ℝ) (ρ : R → ℝ) (χ : K → ℝ) (B N : ℝ) : Prop where
  usesR : ∀ f s, (uses L.l (.inr f, s) : ℝ) ≤ u
  usesC : ∀ a y, (uses L.l (a, .inr y) : ℝ) ≤ u
  uses0 : ∀ i x, (uses L.l (.inl i, .inl x) : ℝ) ≤ υ (i, x)
  row0 : ∀ i, (rowUses L.l (.inl i) : ℝ) ≤ ρ i
  rowf : ∀ f, (rowUses L.l (.inr f) : ℝ) ≤ B
  col0 : ∀ x, (colUses L.l (.inl x) : ℝ) ≤ χ x
  colf : ∀ y, (colUses L.l (.inr y) : ℝ) ≤ B
  card : (L.l.card : ℝ) ≤ N

lemma Bd.mono {L : Lst R K} {u u' : ℝ} {υ υ' : R × K → ℝ} {ρ ρ' : R → ℝ} {χ χ' : K → ℝ} {B B' N N' : ℝ}
    (h : L.Bd u υ ρ χ B N) (h1 : u ≤ u') (h2 : ∀ p, υ p ≤ υ' p) (h3 : ∀ i, ρ i ≤ ρ' i) (h4 : ∀ x, χ x ≤ χ' x) (h5 : B ≤ B')
    (h6 : N ≤ N') : L.Bd u' υ' ρ' χ' B' N' :=
  ⟨fun f s => (h.usesR f s).trans h1, fun a y => (h.usesC a y).trans h1, fun i x => (h.uses0 i x).trans (h2 _),
    fun i => (h.row0 i).trans (h3 i), fun f => (h.rowf f).trans h5, fun x => (h.col0 x).trans (h4 x),
    fun y => (h.colf y).trans h5, h.card.trans h6⟩

/-! ## Union of lists with private formal names -/

section Glue

variable {Θ : Type} [Fintype Θ] [DecidableEq Θ] (L : Θ → Lst R K)

abbrev GF : Type := (t : Θ) × (L t).F
abbrev GY : Type := (t : Θ) × (L t).Y

instance : DecidableEq (GF L) := Sigma.instDecidableEqSigma
instance : DecidableEq (GY L) := Sigma.instDecidableEqSigma
instance : Fintype (GF L) := Sigma.instFintype
instance : Fintype (GY L) := Sigma.instFintype

/-- The names of the rows of the list `t` in the union. -/
def rm (t : Θ) : R ⊕ (L t).F → R ⊕ GF L := Sum.map id fun f => ⟨t, f⟩
def cm (t : Θ) : K ⊕ (L t).Y → K ⊕ GY L := Sum.map id fun f => ⟨t, f⟩

lemma rm_inj (t : Θ) : Function.Injective (rm L t) :=
  Function.injective_id.sumMap (sigma_mk_injective (β := fun t => (L t).F))
lemma cm_inj (t : Θ) : Function.Injective (cm L t) :=
  Function.injective_id.sumMap (sigma_mk_injective (β := fun t => (L t).Y))

/-- The list of the union. -/
def glueL : Finset (Rect (R ⊕ GF L) (K ⊕ GY L)) := univ.biUnion fun t => mapL (rm L t) (cm L t) (L t).l

/-- The union. -/
def glue : Lst R K where
  F := GF L
  Y := GY L
  l := glueL L
  ok := by
    intro ρ h
    obtain ⟨t, -, h⟩ := mem_biUnion.1 h
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h
    exact mapR_ok (rm_inj L t) (cm_inj L t) ((L t).ok r hr)

lemma rm_eq_inl {t : Θ} {a : R ⊕ (L t).F} {i : R} (h : (Sum.inl i : R ⊕ GF L) = rm L t a) : a = .inl i := by
  rcases a with a | a
  · exact congrArg Sum.inl (Sum.inl_injective h).symm
  · exact absurd h (by simp [rm])

lemma cm_eq_inl {t : Θ} {a : K ⊕ (L t).Y} {i : K} (h : (Sum.inl i : K ⊕ GY L) = cm L t a) : a = .inl i := by
  rcases a with a | a
  · exact congrArg Sum.inl (Sum.inl_injective h).symm
  · exact absurd h (by simp [cm])

/-- A row of two different lists is not formal. -/
lemma rm_two {t t' : Θ} (ht : t ≠ t') {a : R ⊕ (L t).F} {a' : R ⊕ (L t').F} (h : rm L t a = rm L t' a') :
    ∃ i, a = .inl i ∧ a' = .inl i := by
  rcases a with a | a <;> rcases a' with a' | a'
  · exact ⟨a, rfl, congrArg Sum.inl (Sum.inl_injective h).symm⟩
  · exact absurd h (by simp [rm])
  · exact absurd h (by simp [rm])
  · exact absurd (congrArg Sigma.fst (Sum.inr_injective h)) ht

lemma cm_two {t t' : Θ} (ht : t ≠ t') {a : K ⊕ (L t).Y} {a' : K ⊕ (L t').Y} (h : cm L t a = cm L t' a') :
    ∃ i, a = .inl i ∧ a' = .inl i := by
  rcases a with a | a <;> rcases a' with a' | a'
  · exact ⟨a, rfl, congrArg Sum.inl (Sum.inl_injective h).symm⟩
  · exact absurd h (by simp [cm])
  · exact absurd h (by simp [cm])
  · exact absurd (congrArg Sigma.fst (Sum.inr_injective h)) ht

lemma glue_sg {Ap Am : Θ → R × K → Prop} (h : ∀ t, (L t).Sg (Ap t) (Am t)) :
    (glue L).Sg (fun p => ∃ t, Ap t p) fun p => ∃ t, Am t p := by
  intro ρ hρ i x
  obtain ⟨t, -, h1⟩ := mem_biUnion.1 hρ
  obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
  constructor <;> intro hp
  · obtain ⟨⟨a, b⟩, e, hp⟩ := mapR_pos (rm_inj L t) (cm_inj L t) hp
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have g1 := rm_eq_inl L e1
    have g2 := cm_eq_inl L e2
    dsimp only at g1 g2
    subst g1; subst g2
    exact ⟨t, (h t r hr i x).1 hp⟩
  · obtain ⟨⟨a, b⟩, e, hp⟩ := mapR_neg (rm_inj L t) (cm_inj L t) hp
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have g1 := rm_eq_inl L e1
    have g2 := cm_eq_inl L e2
    dsimp only at g1 g2
    subst g1; subst g2
    exact ⟨t, (h t r hr i x).2 hp⟩

lemma ext_rm (E : R × K → ℤ) (t : Θ) (q : (R ⊕ (L t).F) × (K ⊕ (L t).Y)) :
    ext E ((rm L t q.1, cm L t q.2) : (R ⊕ GF L) × (K ⊕ GY L)) = ext E q := by
  obtain ⟨a | a, b | b⟩ := q <;> rfl

lemma glue_makes_aux {E : Θ → R × K → ℤ} {Zp Zn : Θ → R × K → Prop} (h : ∀ t, (L t).Makes (E t) (Zp t) (Zn t))
    (cross : ∀ p t t', t ≠ t' → (Zp t p → ¬Zp t' p) ∧ (Zn t p → ¬Zn t' p)) :
    ∃ S ⊆ glueL L, Clean S ∧ (∀ p, ∑ r ∈ S, r.ent p = ext (fun p => ∑ t, E t p) p) ∧
      ∀ r ∈ S, ∀ i x, (r.Pos (.inl i, .inl x) → ∃ t, Zp t (i, x)) ∧ (r.Neg (.inl i, .inl x) → ∃ t, Zn t (i, x)) := by
  choose S hS hc hs hz using h
  -- a place used with the same sign by two different lists
  have pos2 : ∀ t t', t ≠ t' → ∀ r ∈ S t, ∀ r' ∈ S t', ∀ p, (mapR (rm L t) (cm L t) r).Pos p →
      ¬(mapR (rm L t') (cm L t') r').Pos p := by
    intro t t' ht r hr r' hr' p h1 h2
    obtain ⟨⟨a, b⟩, e0, h3⟩ := mapR_pos (rm_inj L t) (cm_inj L t) h1
    obtain ⟨⟨a', b'⟩, e, h4⟩ := mapR_pos (rm_inj L t') (cm_inj L t') h2
    clear h1 h2
    rw [e0] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨i, e3, e4⟩ := rm_two L ht e1
    obtain ⟨x, e5, e6⟩ := cm_two L ht e2
    dsimp only at e3 e4 e5 e6
    subst e3; subst e4; subst e5; subst e6
    exact (cross (i, x) t t' ht).1 ((hz t r hr i x).1 h3) ((hz t' r' hr' i x).1 h4)
  have neg2 : ∀ t t', t ≠ t' → ∀ r ∈ S t, ∀ r' ∈ S t', ∀ p, (mapR (rm L t) (cm L t) r).Neg p →
      ¬(mapR (rm L t') (cm L t') r').Neg p := by
    intro t t' ht r hr r' hr' p h1 h2
    obtain ⟨⟨a, b⟩, e0, h3⟩ := mapR_neg (rm_inj L t) (cm_inj L t) h1
    obtain ⟨⟨a', b'⟩, e, h4⟩ := mapR_neg (rm_inj L t') (cm_inj L t') h2
    clear h1 h2
    rw [e0] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨i, e3, e4⟩ := rm_two L ht e1
    obtain ⟨x, e5, e6⟩ := cm_two L ht e2
    dsimp only at e3 e4 e5 e6
    subst e3; subst e4; subst e5; subst e6
    exact (cross (i, x) t t' ht).2 ((hz t r hr i x).2 h3) ((hz t' r' hr' i x).2 h4)
  refine ⟨univ.biUnion fun t => mapL (rm L t) (cm L t) (S t), ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨t, -, h1⟩ := mem_biUnion.1 hρ
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
    exact mem_biUnion.2 ⟨t, mem_univ _, mem_image_of_mem _ (hS t hr)⟩
  · intro p
    constructor <;> refine card_le_one.2 fun ρ h1 ρ' h2 => ?_ <;>
      obtain ⟨h1, s1⟩ := mem_filter.1 h1 <;> obtain ⟨h2, s2⟩ := mem_filter.1 h2 <;>
      obtain ⟨t, -, h1⟩ := mem_biUnion.1 h1 <;> obtain ⟨t', -, h2⟩ := mem_biUnion.1 h2 <;>
      by_cases ht : t = t'
    · subst ht
      exact card_le_one.1 (clean_mapL (rm_inj L t) (cm_inj L t) (hc t) p).1 _ (mem_filter.2 ⟨h1, s1⟩) _
        (mem_filter.2 ⟨h2, s2⟩)
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
      obtain ⟨r', hr', rfl⟩ := mem_image.1 h2
      exact absurd s2 (pos2 t t' ht r hr r' hr' p s1)
    · subst ht
      exact card_le_one.1 (clean_mapL (rm_inj L t) (cm_inj L t) (hc t) p).2 _ (mem_filter.2 ⟨h1, s1⟩) _
        (mem_filter.2 ⟨h2, s2⟩)
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
      obtain ⟨r', hr', rfl⟩ := mem_image.1 h2
      exact absurd s2 (neg2 t t' ht r hr r' hr' p s1)
  · intro p
    have dis : ∀ t ∈ (univ : Finset Θ), ∀ t' ∈ (univ : Finset Θ), t ≠ t' →
        Disjoint (mapL (rm L t) (cm L t) (S t)) (mapL (rm L t') (cm L t') (S t')) := by
      intro t _ t' _ ht
      refine disjoint_left.2 fun ρ h1 h2 => ?_
      obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
      obtain ⟨r', hr', e⟩ := mem_image.1 h2
      refine pos2 t t' ht r hr r' hr' (mapR (rm L t) (cm L t) r).1 (Or.inl rfl) ?_
      rw [e]; exact Or.inl rfl
    rw [sum_biUnion dis]
    have one : ∀ t, ∑ ρ ∈ mapL (rm L t) (cm L t) (S t), ρ.ent p = ext (E t) p := by
      intro t
      rw [sum_mapL (rm_inj L t) (cm_inj L t)]
      by_cases hp : ∃ q : (R ⊕ (L t).F) × (K ⊕ (L t).Y), p = (rm L t q.1, cm L t q.2)
      · obtain ⟨q, rfl⟩ := hp
        rw [sum_congr rfl fun r _ => mapR_ent (rm_inj L t) (cm_inj L t) r q, hs t q]
        exact (ext_rm L (E t) t q).symm
      · have hp : ∀ q : (R ⊕ (L t).F) × (K ⊕ (L t).Y), p ≠ (rm L t q.1, cm L t q.2) := fun q e => hp ⟨q, e⟩
        rw [sum_congr rfl fun r _ => mapR_ent_zero r hp, sum_const_zero]
        obtain ⟨a | a, b | b⟩ := p
        · exact absurd rfl (hp (.inl a, .inl b))
        · rfl
        · rfl
        · rfl
    rw [sum_congr rfl fun t _ => one t]
    obtain ⟨a | a, b | b⟩ := p
    · rfl
    all_goals exact sum_const_zero
  · intro ρ hρ i x
    obtain ⟨t, -, h1⟩ := mem_biUnion.1 hρ
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
    constructor <;> intro hp
    · obtain ⟨⟨a, b⟩, e, hp⟩ := mapR_pos (rm_inj L t) (cm_inj L t) hp
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have g1 := rm_eq_inl L e1
      have g2 := cm_eq_inl L e2
      dsimp only at g1 g2
      subst g1; subst g2
      exact ⟨t, (hz t r hr i x).1 hp⟩
    · obtain ⟨⟨a, b⟩, e, hp⟩ := mapR_neg (rm_inj L t) (cm_inj L t) hp
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have g1 := rm_eq_inl L e1
      have g2 := cm_eq_inl L e2
      dsimp only at g1 g2
      subst g1; subst g2
      exact ⟨t, (hz t r hr i x).2 hp⟩

/-- **Union of tables**, general form: two tables are never used with the same sign at the same place. -/
theorem glue_makes' {E : Θ → R × K → ℤ} {Zp Zn : Θ → R × K → Prop} (h : ∀ t, (L t).Makes (E t) (Zp t) (Zn t))
    (cross : ∀ p t t', t ≠ t' → (Zp t p → ¬Zp t' p) ∧ (Zn t p → ¬Zn t' p)) :
    (glue L).Makes (fun p => ∑ t, E t p) (fun p => ∃ t, Zp t p) fun p => ∃ t, Zn t p :=
  glue_makes_aux L h cross

/-- **Union of tables**: the values `E t` may meet, but `1` at most once and `-1` at most once at each place. -/
theorem glue_makes {E : Θ → R × K → ℤ} (h : ∀ t, (L t).Gz (E t))
    (cross : ∀ p t t', t ≠ t' → (E t p = 1 → E t' p ≠ 1) ∧ (E t p = -1 → E t' p ≠ -1)) :
    (glue L).Makes (fun p => ∑ t, E t p) (fun p => ∃ t, E t p = 1) fun p => ∃ t, E t p = -1 :=
  glue_makes_aux L h cross

lemma glue_uses (p : (R ⊕ GF L) × (K ⊕ GY L)) :
    uses (glue L).l p ≤ ∑ t, uses (mapL (rm L t) (cm L t) (L t).l) p := by
  unfold uses glue glueL
  rw [filter_biUnion]
  exact card_biUnion_le

lemma glue_rowUses (a : R ⊕ GF L) : rowUses (glue L).l a ≤ ∑ t, rowUses (mapL (rm L t) (cm L t) (L t).l) a := by
  unfold rowUses glue glueL
  rw [filter_biUnion]
  exact card_biUnion_le

lemma glue_colUses (b : K ⊕ GY L) : colUses (glue L).l b ≤ ∑ t, colUses (mapL (rm L t) (cm L t) (L t).l) b := by
  unfold colUses glue glueL
  rw [filter_biUnion]
  exact card_biUnion_le

/-- Only the list `s` uses a formal row of `s`. -/
lemma rm_formal {s t : Θ} {f : (L s).F} {a : R ⊕ (L t).F} (h : (Sum.inr ⟨s, f⟩ : R ⊕ GF L) = rm L t a) : t = s := by
  rcases a with a | a
  · exact absurd h (by simp [rm])
  · exact (congrArg Sigma.fst (Sum.inr_injective h)).symm

lemma cm_formal {s t : Θ} {f : (L s).Y} {a : K ⊕ (L t).Y} (h : (Sum.inr ⟨s, f⟩ : K ⊕ GY L) = cm L t a) : t = s := by
  rcases a with a | a
  · exact absurd h (by simp [cm])
  · exact (congrArg Sigma.fst (Sum.inr_injective h)).symm

lemma glue_usesR {u : ℝ} (hu : 0 ≤ u) (s : Θ) (f : (L s).F) (h : ∀ b, (uses (L s).l (.inr f, b) : ℝ) ≤ u) (b : K ⊕ GY L) :
    (uses (glueL L) ((.inr ⟨s, f⟩ : R ⊕ GF L), b) : ℝ) ≤ u := by
  have h1 := glue_uses L (.inr ⟨s, f⟩, b)
  have h2 : ∑ t, uses (mapL (rm L t) (cm L t) (L t).l) ((.inr ⟨s, f⟩ : R ⊕ GF L), b) =
      uses (mapL (rm L s) (cm L s) (L s).l) ((.inr ⟨s, f⟩ : R ⊕ GF L), b) :=
    sum_eq_single s (fun t _ ht => uses_mapL_zero (rm_inj L t) (cm_inj L t) _ fun q e =>
      ht (rm_formal L (Prod.mk.inj e).1)) fun h => absurd (mem_univ _) h
  refine (Nat.cast_le.2 (h1.trans_eq h2)).trans ?_
  by_cases hb : ∃ b', b = cm L s b'
  · obtain ⟨b', rfl⟩ := hb
    exact (Nat.cast_le.2 (uses_mapL (rm_inj L s) (cm_inj L s) (L s).l (.inr f, b'))).trans (h b')
  · rw [uses_mapL_zero (rm_inj L s) (cm_inj L s) _ fun q e => hb ⟨q.2, (Prod.mk.inj e).2⟩, Nat.cast_zero]
    exact hu

lemma glue_usesC {u : ℝ} (hu : 0 ≤ u) (s : Θ) (y : (L s).Y) (h : ∀ a, (uses (L s).l (a, .inr y) : ℝ) ≤ u) (a : R ⊕ GF L) :
    (uses (glueL L) (a, (.inr ⟨s, y⟩ : K ⊕ GY L)) : ℝ) ≤ u := by
  have h1 := glue_uses L (a, .inr ⟨s, y⟩)
  have h2 : ∑ t, uses (mapL (rm L t) (cm L t) (L t).l) (a, (.inr ⟨s, y⟩ : K ⊕ GY L)) =
      uses (mapL (rm L s) (cm L s) (L s).l) (a, (.inr ⟨s, y⟩ : K ⊕ GY L)) :=
    sum_eq_single s (fun t _ ht => uses_mapL_zero (rm_inj L t) (cm_inj L t) _ fun q e =>
      ht (cm_formal L (Prod.mk.inj e).2)) fun h => absurd (mem_univ _) h
  refine (Nat.cast_le.2 (h1.trans_eq h2)).trans ?_
  by_cases hb : ∃ a', a = rm L s a'
  · obtain ⟨a', rfl⟩ := hb
    exact (Nat.cast_le.2 (uses_mapL (rm_inj L s) (cm_inj L s) (L s).l (a', .inr y))).trans (h a')
  · rw [uses_mapL_zero (rm_inj L s) (cm_inj L s) _ fun q e => hb ⟨q.1, (Prod.mk.inj e).1⟩, Nat.cast_zero]
    exact hu

theorem glue_bd {u B : ℝ} (hu : 0 ≤ u) {υ : Θ → R × K → ℝ} {ρ : Θ → R → ℝ} {χ : Θ → K → ℝ} {N : Θ → ℝ}
    (h : ∀ t, (L t).Bd u (υ t) (ρ t) (χ t) B (N t)) :
    (glue L).Bd u (fun p => ∑ t, υ t p) (fun i => ∑ t, ρ t i) (fun x => ∑ t, χ t x) B (∑ t, N t) := by
  constructor
  · rintro ⟨s, f⟩ b
    exact glue_usesR L hu s f (fun b => (h s).usesR f b) b
  · rintro a ⟨s, y⟩
    exact glue_usesC L hu s y (fun a => (h s).usesC a y) a
  · intro i x
    refine (Nat.cast_le.2 (glue_uses L (.inl i, .inl x))).trans ?_
    rw [Nat.cast_sum]
    exact sum_le_sum fun t _ =>
      (Nat.cast_le.2 (uses_mapL (rm_inj L t) (cm_inj L t) (L t).l (.inl i, .inl x))).trans ((h t).uses0 i x)
  · intro i
    refine (Nat.cast_le.2 (glue_rowUses L (.inl i))).trans ?_
    rw [Nat.cast_sum]
    exact sum_le_sum fun t _ => (Nat.cast_le.2 (rowUses_mapL (rm_inj L t) (L t).l (.inl i))).trans ((h t).row0 i)
  · rintro ⟨s, f⟩
    have h1 := glue_rowUses L (.inr ⟨s, f⟩)
    rw [sum_eq_single s (fun t _ ht => rowUses_mapL_zero _ fun q e => ht (rm_formal L e)) (by simp)] at h1
    exact (Nat.cast_le.2 (h1.trans (rowUses_mapL (rm_inj L s) (L s).l (.inr f)))).trans ((h s).rowf f)
  · intro x
    refine (Nat.cast_le.2 (glue_colUses L (.inl x))).trans ?_
    rw [Nat.cast_sum]
    exact sum_le_sum fun t _ => (Nat.cast_le.2 (colUses_mapL (cm_inj L t) (L t).l (.inl x))).trans ((h t).col0 x)
  · rintro ⟨s, f⟩
    have h1 := glue_colUses L (.inr ⟨s, f⟩)
    rw [sum_eq_single s (fun t _ ht => colUses_mapL_zero _ fun q e => ht (cm_formal L e)) (by simp)] at h1
    exact (Nat.cast_le.2 (h1.trans (colUses_mapL (cm_inj L s) (L s).l (.inr f)))).trans ((h s).colf f)
  · refine (Nat.cast_le.2 (card_biUnion_le (s := univ) (t := fun t => mapL (rm L t) (cm L t) (L t).l))).trans ?_
    rw [Nat.cast_sum]
    exact sum_le_sum fun t _ => (Nat.cast_le.2 card_image_le).trans (h t).card

end Glue

/-! ## Some rows and columns become formal -/

section Assoc

variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (L : Lst (R ⊕ G) (K ⊕ H))

abbrev AF : Type := G ⊕ L.F
abbrev AY : Type := H ⊕ L.Y

instance : DecidableEq (AF L) := instDecidableEqSum
instance : DecidableEq (AY L) := instDecidableEqSum
instance : Fintype (AF L) := instFintypeSum _ _
instance : Fintype (AY L) := instFintypeSum _ _

/-- The new names. -/
def ra : (R ⊕ G) ⊕ L.F → R ⊕ AF L := Equiv.sumAssoc R G L.F
def ca : (K ⊕ H) ⊕ L.Y → K ⊕ AY L := Equiv.sumAssoc K H L.Y

lemma ra_inj : Function.Injective (ra L) := (Equiv.sumAssoc R G L.F).injective
lemma ca_inj : Function.Injective (ca L) := (Equiv.sumAssoc K H L.Y).injective
lemma ra_surj : Function.Surjective (ra L) := (Equiv.sumAssoc R G L.F).surjective
lemma ca_surj : Function.Surjective (ca L) := (Equiv.sumAssoc K H L.Y).surjective

lemma ra_inl {i : R} {a : (R ⊕ G) ⊕ L.F} (h : Sum.inl i = ra L a) : a = .inl (.inl i) := ra_inj L h.symm
lemma ca_inl {i : K} {a : (K ⊕ H) ⊕ L.Y} (h : Sum.inl i = ca L a) : a = .inl (.inl i) := ca_inj L h.symm

def assocL : Finset (Rect (R ⊕ AF L) (K ⊕ AY L)) := mapL (ra L) (ca L) L.l

/-- The rows `G` and the columns `H` become formal. -/
def assoc : Lst R K where
  F := AF L
  Y := AY L
  l := assocL L
  ok := by
    intro ρ h
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h
    exact mapR_ok (ra_inj L) (ca_inj L) (L.ok r hr)

lemma assoc_sg_aux {S : Finset (Rect ((R ⊕ G) ⊕ L.F) ((K ⊕ H) ⊕ L.Y))} {Ap Am : (R ⊕ G) × (K ⊕ H) → Prop}
    (h : ∀ r ∈ S, ∀ i x, (r.Pos (.inl i, .inl x) → Ap (i, x)) ∧ (r.Neg (.inl i, .inl x) → Am (i, x))) :
    ∀ ρ ∈ mapL (ra L) (ca L) S, ∀ i x, (ρ.Pos (.inl i, .inl x) → Ap (.inl i, .inl x)) ∧
      (ρ.Neg (.inl i, .inl x) → Am (.inl i, .inl x)) := by
  intro ρ hρ i x
  obtain ⟨r, hr, rfl⟩ := mem_image.1 hρ
  constructor <;> intro hp
  · obtain ⟨⟨a, b⟩, e, hp⟩ := mapR_pos (ra_inj L) (ca_inj L) hp
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have g1 := ra_inl L e1
    have g2 := ca_inl L e2
    dsimp only at g1 g2
    subst g1; subst g2
    exact (h r hr _ _).1 hp
  · obtain ⟨⟨a, b⟩, e, hp⟩ := mapR_neg (ra_inj L) (ca_inj L) hp
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have g1 := ra_inl L e1
    have g2 := ca_inl L e2
    dsimp only at g1 g2
    subst g1; subst g2
    exact (h r hr _ _).2 hp

lemma assoc_sg {Ap Am : (R ⊕ G) × (K ⊕ H) → Prop} (h : L.Sg Ap Am) :
    L.assoc.Sg (fun p => Ap (.inl p.1, .inl p.2)) fun p => Am (.inl p.1, .inl p.2) := assoc_sg_aux L h

lemma assoc_makes_aux {D : R × K → ℤ} {Zp Zn : (R ⊕ G) × (K ⊕ H) → Prop} (h : L.Makes (ext D) Zp Zn) :
    ∃ S ⊆ assocL L, Clean S ∧ (∀ p, ∑ r ∈ S, r.ent p = ext D p) ∧
      ∀ r ∈ S, ∀ i x, (r.Pos (.inl i, .inl x) → Zp (.inl i, .inl x)) ∧ (r.Neg (.inl i, .inl x) → Zn (.inl i, .inl x)) := by
  obtain ⟨S, hS, hc, hs, hz⟩ := h
  refine ⟨mapL (ra L) (ca L) S, image_subset_image hS, clean_mapL (ra_inj L) (ca_inj L) hc, fun p => ?_,
    assoc_sg_aux L hz⟩
  rw [sum_mapL (ra_inj L) (ca_inj L)]
  obtain ⟨a, b⟩ := p
  obtain ⟨a, rfl⟩ := ra_surj L a
  obtain ⟨b, rfl⟩ := ca_surj L b
  rw [sum_congr rfl fun r _ => mapR_ent (ra_inj L) (ca_inj L) r (a, b), hs]
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> rfl

lemma assoc_makes {D : R × K → ℤ} {Zp Zn : (R ⊕ G) × (K ⊕ H) → Prop} (h : L.Makes (ext D) Zp Zn) :
    L.assoc.Makes D (fun p => Zp (.inl p.1, .inl p.2)) fun p => Zn (.inl p.1, .inl p.2) := assoc_makes_aux L h

theorem assoc_bd {u u' B N : ℝ} {υ : (R ⊕ G) × (K ⊕ H) → ℝ} {ρ : R ⊕ G → ℝ} {χ : K ⊕ H → ℝ} (h : L.Bd u υ ρ χ B N)
    (hu : u ≤ u') (h1 : ∀ p, υ p ≤ u') (h2 : ∀ g, ρ (.inr g) ≤ B) (h3 : ∀ g, χ (.inr g) ≤ B) :
    L.assoc.Bd u' (fun p => υ (.inl p.1, .inl p.2)) (fun i => ρ (.inl i)) (fun x => χ (.inl x)) B N := by
  have us : ∀ q, (uses L.l q : ℝ) ≤ u' := by
    rintro ⟨a | a, b | b⟩
    exacts [(h.uses0 a b).trans (h1 _), (h.usesC _ b).trans hu, (h.usesR a _).trans hu, (h.usesR a _).trans hu]
  have al : ∀ p, (uses (assocL L) p : ℝ) ≤ u' := by
    rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := ra_surj L a
    obtain ⟨b, rfl⟩ := ca_surj L b
    exact (Nat.cast_le.2 (uses_mapL (ra_inj L) (ca_inj L) L.l (a, b))).trans (us (a, b))
  refine ⟨fun f s => al _, fun a y => al _, fun i x => ?_, fun i => ?_, fun f => ?_, fun x => ?_, fun f => ?_, ?_⟩
  · exact (Nat.cast_le.2 (uses_mapL (ra_inj L) (ca_inj L) L.l (.inl (.inl i), .inl (.inl x)))).trans
      (h.uses0 _ _)
  · exact (Nat.cast_le.2 (rowUses_mapL (ψ := ca L) (ra_inj L) L.l (.inl (.inl i)))).trans (h.row0 _)
  · rcases f with f | f
    · exact (Nat.cast_le.2 (rowUses_mapL (ψ := ca L) (ra_inj L) L.l (.inl (.inr f)))).trans ((h.row0 _).trans (h2 f))
    · exact (Nat.cast_le.2 (rowUses_mapL (ψ := ca L) (ra_inj L) L.l (.inr f))).trans (h.rowf f)
  · exact (Nat.cast_le.2 (colUses_mapL (φ := ra L) (ca_inj L) L.l (.inl (.inl x)))).trans (h.col0 _)
  · rcases f with f | f
    · exact (Nat.cast_le.2 (colUses_mapL (φ := ra L) (ca_inj L) L.l (.inl (.inr f)))).trans ((h.col0 _).trans (h3 f))
    · exact (Nat.cast_le.2 (colUses_mapL (φ := ra L) (ca_inj L) L.l (.inr f))).trans (h.colf f)
  · exact (Nat.cast_le.2 card_image_le).trans h.card

end Assoc

end Lst

end Groups.Lists
