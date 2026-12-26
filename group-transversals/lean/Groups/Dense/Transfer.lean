module

public import Groups.Steps
public import Groups.Sparse.Lists

/-!
# Change of the base, hidden columns, transfers

`push`: a list on `R₁ × K₁` seen on `R₂ × K₂`; `hide`: some columns become formal; `transfer`: from a network on `J`, the list which
generates `f (e_c - e_c')ᵀ` for every `f : J → {-1, 0, 1}` with sum zero.
-/

@[expose] public section

namespace Groups.Lists

open Finset

namespace Lst

section Push

variable {R₁ K₁ R₂ K₂ : Type} [DecidableEq R₁] [DecidableEq K₁] [DecidableEq R₂] [DecidableEq K₂] (L : Lst R₁ K₁)
  (φ : R₁ → R₂) (ψ : K₁ → K₂) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)

/-- The names of the rows in the larger base. -/
def pr : R₁ ⊕ L.F → R₂ ⊕ L.F := Sum.map φ id
def pc : K₁ ⊕ L.Y → K₂ ⊕ L.Y := Sum.map ψ id

include hφ in
lemma pr_inj : Function.Injective (pr L φ) := hφ.sumMap Function.injective_id
include hψ in
lemma pc_inj : Function.Injective (pc L ψ) := hψ.sumMap Function.injective_id

lemma pr_inl {i : R₂} {a : R₁ ⊕ L.F} (h : Sum.inl i = pr L φ a) : ∃ i', a = .inl i' ∧ i = φ i' := by
  rcases a with a | a
  · exact ⟨a, rfl, Sum.inl_injective h⟩
  · exact absurd h (by simp [pr])

lemma pc_inl {i : K₂} {a : K₁ ⊕ L.Y} (h : Sum.inl i = pc L ψ a) : ∃ i', a = .inl i' ∧ i = ψ i' := by
  rcases a with a | a
  · exact ⟨a, rfl, Sum.inl_injective h⟩
  · exact absurd h (by simp [pc])

/-- The list on a larger base. -/
def push : Lst R₂ K₂ where
  F := L.F
  Y := L.Y
  l := mapL (pr L φ) (pc L ψ) L.l
  ok := by
    intro ρ h
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h
    exact mapR_ok (pr_inj L φ hφ) (pc_inj L ψ hψ) (L.ok r hr)

include hφ hψ in
lemma push_signs {S : Finset (Rect (R₁ ⊕ L.F) (K₁ ⊕ L.Y))} {Zp Zn : R₁ × K₁ → Prop} {Zp' Zn' : R₂ × K₂ → Prop}
    (h : ∀ r ∈ S, ∀ i x, (r.Pos (.inl i, .inl x) → Zp (i, x)) ∧ (r.Neg (.inl i, .inl x) → Zn (i, x)))
    (h1 : ∀ i x, Zp (i, x) → Zp' (φ i, ψ x)) (h2 : ∀ i x, Zn (i, x) → Zn' (φ i, ψ x)) :
    ∀ ρ ∈ mapL (pr L φ) (pc L ψ) S, ∀ i x, (ρ.Pos (.inl i, .inl x) → Zp' (i, x)) ∧ (ρ.Neg (.inl i, .inl x) → Zn' (i, x)) := by
  intro ρ hρ i x
  obtain ⟨r, hr, rfl⟩ := mem_image.1 hρ
  constructor <;> intro hp
  · obtain ⟨⟨a, b⟩, e, hp⟩ := mapR_pos (pr_inj L φ hφ) (pc_inj L ψ hψ) hp
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨i', g1, rfl⟩ := pr_inl L φ e1
    obtain ⟨x', g2, rfl⟩ := pc_inl L ψ e2
    dsimp only at g1 g2
    subst g1; subst g2
    exact h1 _ _ ((h r hr _ _).1 hp)
  · obtain ⟨⟨a, b⟩, e, hp⟩ := mapR_neg (pr_inj L φ hφ) (pc_inj L ψ hψ) hp
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨i', g1, rfl⟩ := pr_inl L φ e1
    obtain ⟨x', g2, rfl⟩ := pc_inl L ψ e2
    dsimp only at g1 g2
    subst g1; subst g2
    exact h2 _ _ ((h r hr _ _).2 hp)

lemma push_sg {Ap Am : R₁ × K₁ → Prop} {Ap' Am' : R₂ × K₂ → Prop} (h : L.Sg Ap Am) (h1 : ∀ i x, Ap (i, x) → Ap' (φ i, ψ x))
    (h2 : ∀ i x, Am (i, x) → Am' (φ i, ψ x)) : (L.push φ ψ hφ hψ).Sg Ap' Am' := push_signs L φ ψ hφ hψ h h1 h2

include hφ hψ in
lemma push_makes_aux {E : R₁ × K₁ → ℤ} {Zp Zn : R₁ × K₁ → Prop} {E' : R₂ × K₂ → ℤ} {Zp' Zn' : R₂ × K₂ → Prop}
    (h : L.Makes E Zp Zn) (h1 : ∀ i x, E' (φ i, ψ x) = E (i, x)) (h2 : ∀ p, (∀ i x, p ≠ (φ i, ψ x)) → E' p = 0)
    (h3 : ∀ i x, Zp (i, x) → Zp' (φ i, ψ x)) (h4 : ∀ i x, Zn (i, x) → Zn' (φ i, ψ x)) :
    ∃ S ⊆ mapL (pr L φ) (pc L ψ) L.l, Clean S ∧ (∀ p, ∑ r ∈ S, r.ent p = ext E' p) ∧
      ∀ r ∈ S, ∀ i x, (r.Pos (.inl i, .inl x) → Zp' (i, x)) ∧ (r.Neg (.inl i, .inl x) → Zn' (i, x)) := by
  obtain ⟨S, hS, hc, hs, hz⟩ := h
  refine ⟨mapL (pr L φ) (pc L ψ) S, image_subset_image hS, clean_mapL (pr_inj L φ hφ) (pc_inj L ψ hψ) hc, fun p => ?_,
    push_signs L φ ψ hφ hψ hz h3 h4⟩
  rw [sum_mapL (pr_inj L φ hφ) (pc_inj L ψ hψ)]
  by_cases hp : ∃ q : (R₁ ⊕ L.F) × (K₁ ⊕ L.Y), p = (pr L φ q.1, pc L ψ q.2)
  · obtain ⟨q, rfl⟩ := hp
    rw [sum_congr rfl fun r _ => mapR_ent (pr_inj L φ hφ) (pc_inj L ψ hψ) r q, hs q]
    obtain ⟨a | a, b | b⟩ := q
    · exact (h1 a b).symm
    · rfl
    · rfl
    · rfl
  · have hp : ∀ q : (R₁ ⊕ L.F) × (K₁ ⊕ L.Y), p ≠ (pr L φ q.1, pc L ψ q.2) := fun q e => hp ⟨q, e⟩
    rw [sum_congr rfl fun r _ => mapR_ent_zero r hp, sum_const_zero]
    obtain ⟨a | a, b | b⟩ := p
    · refine (h2 (a, b) fun i x e => hp (.inl i, .inl x) ?_).symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl
    · rfl
    · rfl
    · rfl

lemma push_makes {E : R₁ × K₁ → ℤ} {Zp Zn : R₁ × K₁ → Prop} {E' : R₂ × K₂ → ℤ} (Zp' Zn' : R₂ × K₂ → Prop)
    (h : L.Makes E Zp Zn) (h1 : ∀ i x, E' (φ i, ψ x) = E (i, x)) (h2 : ∀ p, (∀ i x, p ≠ (φ i, ψ x)) → E' p = 0)
    (h3 : ∀ i x, Zp (i, x) → Zp' (φ i, ψ x)) (h4 : ∀ i x, Zn (i, x) → Zn' (φ i, ψ x)) :
    (L.push φ ψ hφ hψ).Makes E' Zp' Zn' := push_makes_aux L φ ψ hφ hψ h h1 h2 h3 h4

lemma push_gz {E : R₁ × K₁ → ℤ} {E' : R₂ × K₂ → ℤ} (h : L.Gz E) (h1 : ∀ i x, E' (φ i, ψ x) = E (i, x))
    (h2 : ∀ p, (∀ i x, p ≠ (φ i, ψ x)) → E' p = 0) : (L.push φ ψ hφ hψ).Gz E' :=
  push_makes L φ ψ hφ hψ _ _ h h1 h2 (fun i x h => (h1 i x).trans h) fun i x h => (h1 i x).trans h

theorem push_bd {u B N : ℝ} {υ : R₁ × K₁ → ℝ} {ρ : R₁ → ℝ} {χ : K₁ → ℝ} {υ' : R₂ × K₂ → ℝ} {ρ' : R₂ → ℝ} {χ' : K₂ → ℝ}
    (h : L.Bd u υ ρ χ B N) (hu : 0 ≤ u) (h1 : ∀ i x, υ (i, x) ≤ υ' (φ i, ψ x)) (h1' : ∀ p, 0 ≤ υ' p) (h2 : ∀ i, ρ i ≤ ρ' (φ i))
    (h2' : ∀ i, 0 ≤ ρ' i) (h3 : ∀ x, χ x ≤ χ' (ψ x)) (h3' : ∀ x, 0 ≤ χ' x) : (L.push φ ψ hφ hψ).Bd u υ' ρ' χ' B N := by
  have us : ∀ p, (∀ q : (R₁ ⊕ L.F) × (K₁ ⊕ L.Y), p ≠ (pr L φ q.1, pc L ψ q.2)) → uses (mapL (pr L φ) (pc L ψ) L.l) p = 0 :=
    fun p => uses_mapL_zero (pr_inj L φ hφ) (pc_inj L ψ hψ) L.l
  have ul := fun q => (Nat.cast_le (α := ℝ)).2 (uses_mapL (pr_inj L φ hφ) (pc_inj L ψ hψ) L.l q)
  refine ⟨fun f s => ?_, fun a y => ?_, fun i x => ?_, fun i => ?_, fun f => ?_, fun x => ?_, fun y => ?_, ?_⟩
  · change (uses (mapL (pr L φ) (pc L ψ) L.l) (.inr f, s) : ℝ) ≤ u
    by_cases hs : ∃ s', s = pc L ψ s'
    · obtain ⟨s', rfl⟩ := hs
      exact (ul (.inr f, s')).trans (h.usesR f s')
    · rw [us _ fun q e => hs ⟨q.2, (Prod.mk.inj e).2⟩, Nat.cast_zero]; exact hu
  · change (uses (mapL (pr L φ) (pc L ψ) L.l) (a, .inr y) : ℝ) ≤ u
    by_cases hs : ∃ s', a = pr L φ s'
    · obtain ⟨s', rfl⟩ := hs
      exact (ul (s', .inr y)).trans (h.usesC s' y)
    · rw [us _ fun q e => hs ⟨q.1, (Prod.mk.inj e).1⟩, Nat.cast_zero]; exact hu
  · change (uses (mapL (pr L φ) (pc L ψ) L.l) (.inl i, .inl x) : ℝ) ≤ _
    by_cases hs : ∃ i' x', i = φ i' ∧ x = ψ x'
    · obtain ⟨i', x', rfl, rfl⟩ := hs
      exact (ul (.inl i', .inl x')).trans ((h.uses0 i' x').trans (h1 i' x'))
    · rw [us _ fun q e => ?_, Nat.cast_zero]
      · exact h1' _
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        obtain ⟨i', -, g1⟩ := pr_inl L φ e1
        obtain ⟨x', -, g2⟩ := pc_inl L ψ e2
        exact hs ⟨i', x', g1, g2⟩
  · change (rowUses (mapL (pr L φ) (pc L ψ) L.l) (.inl i) : ℝ) ≤ _
    by_cases hs : ∃ i', i = φ i'
    · obtain ⟨i', rfl⟩ := hs
      exact (Nat.cast_le.2 (rowUses_mapL (ψ := pc L ψ) (pr_inj L φ hφ) L.l (.inl i'))).trans ((h.row0 i').trans (h2 i'))
    · rw [rowUses_mapL_zero L.l fun a e => ?_, Nat.cast_zero]
      · exact h2' _
      · obtain ⟨i', -, g1⟩ := pr_inl L φ e
        exact hs ⟨i', g1⟩
  · exact (Nat.cast_le.2 (rowUses_mapL (ψ := pc L ψ) (pr_inj L φ hφ) L.l (.inr f))).trans (h.rowf f)
  · change (colUses (mapL (pr L φ) (pc L ψ) L.l) (.inl x) : ℝ) ≤ _
    by_cases hs : ∃ x', x = ψ x'
    · obtain ⟨x', rfl⟩ := hs
      exact (Nat.cast_le.2 (colUses_mapL (φ := pr L φ) (pc_inj L ψ hψ) L.l (.inl x'))).trans ((h.col0 x').trans (h3 x'))
    · rw [colUses_mapL_zero L.l fun a e => ?_, Nat.cast_zero]
      · exact h3' _
      · obtain ⟨x', -, g1⟩ := pc_inl L ψ e
        exact hs ⟨x', g1⟩
  · exact (Nat.cast_le.2 (colUses_mapL (φ := pr L φ) (pc_inj L ψ hψ) L.l (.inr y))).trans (h.colf y)
  · exact (Nat.cast_le.2 card_image_le).trans h.card

end Push

/-! ## A separate bound for the formal rows -/

section Rf

variable {R K : Type} [DecidableEq R] [DecidableEq K]

/-- A formal row is used at most `C` times. -/
def Rf (L : Lst R K) (C : ℝ) : Prop := ∀ f, (rowUses L.l (.inr f) : ℝ) ≤ C

lemma push_rf {R₂ K₂ : Type} [DecidableEq R₂] [DecidableEq K₂] {L : Lst R K} {C : ℝ} (h : L.Rf C) (φ : R → R₂) (ψ : K → K₂)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) : (L.push φ ψ hφ hψ).Rf C := fun f =>
  (Nat.cast_le.2 (rowUses_mapL (ψ := pc L ψ) (pr_inj L φ hφ) L.l (.inr f))).trans (h f)

lemma glue_rf {Θ : Type} [Fintype Θ] [DecidableEq Θ] {L : Θ → Lst R K} {C : ℝ} (h : ∀ t, (L t).Rf C) : (glue L).Rf C := by
  rintro ⟨s, f⟩
  have h1 := glue_rowUses L (.inr ⟨s, f⟩)
  rw [sum_eq_single s (fun t _ ht => rowUses_mapL_zero _ fun q e => ht (rm_formal L e)) (by simp)] at h1
  exact (Nat.cast_le.2 (h1.trans (rowUses_mapL (rm_inj L s) (L s).l (.inr f)))).trans (h s f)

/-! ## Hidden columns -/

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The columns `H` become formal. -/
def hide (L : Lst R (K ⊕ H)) : Lst R K :=
  (L.push (Sum.inl : R → R ⊕ Empty) id Sum.inl_injective Function.injective_id).assoc

lemma hide_sg {L : Lst R (K ⊕ H)} {Ap Am : R × K → Prop}
    (h : L.Sg (fun p => ∀ x, p.2 = .inl x → Ap (p.1, x)) fun p => ∀ x, p.2 = .inl x → Am (p.1, x)) : L.hide.Sg Ap Am := by
  have h1 := assoc_sg _ (push_sg L (Sum.inl : R → R ⊕ Empty) id Sum.inl_injective Function.injective_id
    (Ap' := fun p => ∀ i x, p = (.inl i, .inl x) → Ap (i, x)) (Am' := fun p => ∀ i x, p = (.inl i, .inl x) → Am (i, x)) h
    (fun i x hx i' x' e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← Sum.inl_injective e1]; exact hx x' e2)
    (fun i x hx i' x' e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← Sum.inl_injective e1]; exact hx x' e2))
  exact fun r hr i x => ⟨fun hp => (h1 r hr i x).1 hp i x rfl, fun hp => (h1 r hr i x).2 hp i x rfl⟩

/-- The hidden columns must have the value zero. -/
lemma hide_makes {L : Lst R (K ⊕ H)} {E : R × (K ⊕ H) → ℤ} {Zp Zn : R × (K ⊕ H) → Prop} (h : L.Makes E Zp Zn)
    (h0 : ∀ i y, E (i, .inr y) = 0) :
    L.hide.Makes (fun p => E (p.1, .inl p.2)) (fun p => Zp (p.1, .inl p.2)) fun p => Zn (p.1, .inl p.2) := by
  have h1 := push_makes L (Sum.inl : R → R ⊕ Empty) id Sum.inl_injective Function.injective_id
    (E' := ext fun p : R × K => E (p.1, .inl p.2)) (fun p => ∃ i x, p = (.inl i, x) ∧ Zp (i, x))
    (fun p => ∃ i x, p = (.inl i, x) ∧ Zn (i, x)) h (by
      rintro i (x | y)
      · rfl
      · exact (h0 i y).symm) (by
      rintro ⟨i | i, x⟩ hp
      · exact absurd rfl (hp i x)
      · exact i.elim) (fun i x h => ⟨i, x, rfl, h⟩) fun i x h => ⟨i, x, rfl, h⟩
  obtain ⟨S, hS, hc, hs, hz⟩ := assoc_makes _ h1
  refine ⟨S, hS, hc, hs, fun r hr i x => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨i', x', e, h2⟩ := (hz r hr i x).1 hp
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← Sum.inl_injective e1] at h2
    change Sum.inl x = x' at e2
    rwa [← e2] at h2
  · obtain ⟨i', x', e, h2⟩ := (hz r hr i x).2 hp
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← Sum.inl_injective e1] at h2
    change Sum.inl x = x' at e2
    rwa [← e2] at h2

lemma hide_bd {L : Lst R (K ⊕ H)} {u υ ρ χ B N : ℝ} {υf : R × (K ⊕ H) → ℝ} {χf : K ⊕ H → ℝ}
    (h : L.Bd u υf (fun _ => ρ) χf B N) (hu : 0 ≤ u) (hυ : 0 ≤ υ) (hυu : υ ≤ u) (hρ : 0 ≤ ρ) (hχ : 0 ≤ χ) (hB : 0 ≤ B)
    (h1 : ∀ i x, υf (i, .inl x) ≤ υ) (h2 : ∀ i y, υf (i, .inr y) ≤ u) (h3 : ∀ x, χf (.inl x) ≤ χ) (h4 : ∀ y, χf (.inr y) ≤ B) :
    L.hide.Bd u (fun _ => υ) (fun _ => ρ) (fun _ => χ) B N := by
  have g := push_bd L (Sum.inl : R → R ⊕ Empty) id Sum.inl_injective Function.injective_id
    (υ' := fun p => p.2.elim (fun _ => υ) fun _ => u) (ρ' := fun _ => ρ) (χ' := fun s => s.elim (fun _ => χ) fun _ => B) h hu
    (by rintro i (x | y); exacts [h1 i x, h2 i y]) (by rintro ⟨i, x | y⟩; exacts [hυ, hu]) (fun _ => le_rfl) (fun _ => hρ)
    (by rintro (x | y); exacts [h3 x, h4 y]) (by rintro (x | y); exacts [hχ, hB])
  exact assoc_bd _ g le_rfl (by rintro ⟨i, x | y⟩; exacts [hυu, le_rfl]) (fun g => g.elim) fun _ => le_rfl

lemma hide_rf {L : Lst R (K ⊕ H)} {C : ℝ} (h : L.Rf C) : L.hide.Rf C := by
  rintro (f | f)
  · exact f.elim
  · exact (Nat.cast_le.2 (rowUses_mapL (ψ := ca _) (ra_inj _) _ (.inr f))).trans
      (push_rf h (Sum.inl : R → R ⊕ Empty) id Sum.inl_injective Function.injective_id f)

end Rf

end Lst

/-! ## Transfers -/

/-- A network on `T`, with degrees at most `C` and at most `M` arcs. -/
structure Net (T : Type) [Fintype T] [DecidableEq T] (C M : ℝ) where
  F : Type
  [fF : Fintype F]
  [dF : DecidableEq F]
  A : Finset ((T ⊕ F) × (T ⊕ F))
  ne : ∀ e ∈ A, e.1 ≠ e.2
  deg : ∀ v, ((A.filter fun e => e.1 = v ∨ e.2 = v).card : ℝ) ≤ C
  card : (A.card : ℝ) ≤ M
  route : ∀ f : T → ℤ, (∀ t, f t = -1 ∨ f t = 0 ∨ f t = 1) → ∑ t, f t = 0 → ∃ S ⊆ A,
    (∀ t, (S.filter fun e => e.1 = .inl t).card = (if f t = 1 then 1 else 0) ∧
      (S.filter fun e => e.2 = .inl t).card = if f t = -1 then 1 else 0) ∧
    ∀ v : F, (S.filter fun e => e.1 = .inr v).card = (S.filter fun e => e.2 = .inr v).card ∧
      (S.filter fun e => e.1 = .inr v).card ≤ 1

attribute [instance] Net.fF Net.dF

section Transfer

variable {T K : Type} [Fintype T] [DecidableEq T] [DecidableEq K] {C M : ℝ} (N : Net T C M)

/-- The rectangle of an arc. -/
def arcR (c c' : K) (e : (T ⊕ N.F) × (T ⊕ N.F)) : Rect (T ⊕ N.F) (K ⊕ Empty) := ((e.1, .inl c), (e.2, .inl c'))

lemma arcR_inj (c c' : K) : Function.Injective (arcR N c c') := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [arcR, Prod.mk.injEq] at h
  exact Prod.ext h.1.1 h.2.1

/-- An arc is allowed if its use at the real rows respects the signs of the column `c`. -/
def ArcOk (Pp Pn : T → Prop) (e : (T ⊕ N.F) × (T ⊕ N.F)) : Prop := (∀ t, e.1 = .inl t → Pp t) ∧ ∀ t, e.2 = .inl t → Pn t

open scoped Classical in
/-- The rectangles of the allowed arcs. -/
noncomputable def trL (c c' : K) (Pp Pn : T → Prop) : Finset (Rect (T ⊕ N.F) (K ⊕ Empty)) :=
  (N.A.filter (ArcOk N Pp Pn)).image (arcR N c c')

lemma mem_trL {c c' : K} {Pp Pn : T → Prop} {r : Rect (T ⊕ N.F) (K ⊕ Empty)} :
    r ∈ trL N c c' Pp Pn ↔ ∃ e ∈ N.A, ArcOk N Pp Pn e ∧ arcR N c c' e = r := by
  classical
  unfold trL
  simp only [mem_image, mem_filter, and_assoc]

/-- The transfer from the column `c` to the column `c'`. -/
noncomputable def transfer (c c' : K) (hc : c ≠ c') (Pp Pn : T → Prop) : Lst T K where
  F := N.F
  Y := Empty
  l := trL N c c' Pp Pn
  ok := by
    intro r hr
    obtain ⟨e, he, -, rfl⟩ := (mem_trL N).1 hr
    exact ⟨N.ne e he, fun h => hc (Sum.inl_injective h)⟩

variable {c c' : K} (hc : c ≠ c') {Pp Pn : T → Prop}

lemma arcR_pos {e : (T ⊕ N.F) × (T ⊕ N.F)} {a : T ⊕ N.F} {s : K ⊕ Empty} :
    (arcR N c c' e).Pos (a, s) ↔ (e.1 = a ∧ s = .inl c) ∨ (e.2 = a ∧ s = .inl c') := by
  unfold arcR Rect.Pos
  simp only [Prod.mk.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  exacts [Or.inl ⟨h1.symm, h2⟩, Or.inr ⟨h1.symm, h2⟩, Or.inl ⟨h1.symm, h2⟩, Or.inr ⟨h1.symm, h2⟩]

lemma arcR_neg {e : (T ⊕ N.F) × (T ⊕ N.F)} {a : T ⊕ N.F} {s : K ⊕ Empty} :
    (arcR N c c' e).Neg (a, s) ↔ (e.1 = a ∧ s = .inl c') ∨ (e.2 = a ∧ s = .inl c) := by
  unfold arcR Rect.Neg
  simp only [Prod.mk.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  exacts [Or.inl ⟨h1.symm, h2⟩, Or.inr ⟨h1.symm, h2⟩, Or.inl ⟨h1.symm, h2⟩, Or.inr ⟨h1.symm, h2⟩]

lemma transfer_sg : (transfer N c c' hc Pp Pn).Sg (fun p => (p.2 = c ∧ Pp p.1) ∨ (p.2 = c' ∧ Pn p.1))
    fun p => (p.2 = c ∧ Pn p.1) ∨ (p.2 = c' ∧ Pp p.1) := by
  intro r hr t s
  obtain ⟨e, -, ⟨h1, h2⟩, rfl⟩ := (mem_trL N).1 hr
  constructor <;> intro hp
  · rcases (arcR_pos N).1 hp with ⟨h3, h4⟩ | ⟨h3, h4⟩
    exacts [Or.inl ⟨Sum.inl_injective h4, h1 t h3⟩, Or.inr ⟨Sum.inl_injective h4, h2 t h3⟩]
  · rcases (arcR_neg N).1 hp with ⟨h3, h4⟩ | ⟨h3, h4⟩
    exacts [Or.inr ⟨Sum.inl_injective h4, h1 t h3⟩, Or.inl ⟨Sum.inl_injective h4, h2 t h3⟩]

/-- The values of a transfer. -/
def trE (f : T → ℤ) (c c' : K) (p : T × K) : ℤ := f p.1 * ((if p.2 = c then 1 else 0) - if p.2 = c' then 1 else 0)

include hc in
lemma transfer_gz_aux {f : T → ℤ} (hf : ∀ t, f t = -1 ∨ f t = 0 ∨ f t = 1) (h0 : ∑ t, f t = 0) (hp : ∀ t, f t = 1 → Pp t)
    (hn : ∀ t, f t = -1 → Pn t) : ∃ S ⊆ trL N c c' Pp Pn, Clean S ∧ (∀ p, ∑ r ∈ S, r.ent p = ext (trE f c c') p) ∧
      ∀ r ∈ S, ∀ t s, (r.Pos (.inl t, .inl s) → trE f c c' (t, s) = 1) ∧ (r.Neg (.inl t, .inl s) → trE f c c' (t, s) = -1) := by
  obtain ⟨S, hS, h1, h2⟩ := N.route f hf h0
  have out1 : ∀ t, ∀ e ∈ S, e.1 = .inl t → f t = 1 := by
    intro t e he h
    have := (h1 t).1
    by_contra h'
    rw [if_neg h', card_eq_zero] at this
    exact notMem_empty e (this ▸ mem_filter.2 ⟨he, h⟩)
  have in1 : ∀ t, ∀ e ∈ S, e.2 = .inl t → f t = -1 := by
    intro t e he h
    have := (h1 t).2
    by_contra h'
    rw [if_neg h', card_eq_zero] at this
    exact notMem_empty e (this ▸ mem_filter.2 ⟨he, h⟩)
  have out2 : ∀ a, (S.filter fun e => e.1 = a).card ≤ 1 := by
    rintro (t | v)
    · rw [(h1 t).1]; split_ifs <;> norm_num
    · exact (h2 v).2
  have in2 : ∀ a, (S.filter fun e => e.2 = a).card ≤ 1 := by
    rintro (t | v)
    · rw [(h1 t).2]; split_ifs <;> norm_num
    · rw [← (h2 v).1]; exact (h2 v).2
  have cc : (Sum.inl c : K ⊕ Empty) ≠ .inl c' := fun h => hc (Sum.inl_injective h)
  refine ⟨S.image (arcR N c c'), fun r hr => ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hr
    exact (mem_trL N).2 ⟨e, hS he, ⟨fun t h => hp t (out1 t e he h), fun t h => hn t (in1 t e he h)⟩, rfl⟩
  · rintro ⟨a, s⟩
    constructor <;> refine card_le_one.2 fun r hr r' hr' => ?_ <;>
      obtain ⟨hr, s1⟩ := mem_filter.1 hr <;> obtain ⟨hr', s2⟩ := mem_filter.1 hr' <;>
      obtain ⟨e, he, rfl⟩ := mem_image.1 hr <;> obtain ⟨e', he', rfl⟩ := mem_image.1 hr'
    · rcases (arcR_pos N).1 s1 with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases (arcR_pos N).1 s2 with ⟨g3, g4⟩ | ⟨g3, g4⟩
      · rw [card_le_one.1 (out2 a) e (mem_filter.2 ⟨he, g1⟩) e' (mem_filter.2 ⟨he', g3⟩)]
      · exact absurd (g2.symm.trans g4) cc
      · exact absurd (g4.symm.trans g2) cc
      · rw [card_le_one.1 (in2 a) e (mem_filter.2 ⟨he, g1⟩) e' (mem_filter.2 ⟨he', g3⟩)]
    · rcases (arcR_neg N).1 s1 with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases (arcR_neg N).1 s2 with ⟨g3, g4⟩ | ⟨g3, g4⟩
      · rw [card_le_one.1 (out2 a) e (mem_filter.2 ⟨he, g1⟩) e' (mem_filter.2 ⟨he', g3⟩)]
      · exact absurd (g4.symm.trans g2) cc
      · exact absurd (g2.symm.trans g4) cc
      · rw [card_le_one.1 (in2 a) e (mem_filter.2 ⟨he, g1⟩) e' (mem_filter.2 ⟨he', g3⟩)]
  · rintro ⟨a, s⟩
    rw [sum_image fun _ _ _ _ h => arcR_inj N c c' h]
    have e1 : ∀ e : (T ⊕ N.F) × (T ⊕ N.F), (arcR N c c' e).ent (a, s) =
        ((if e.1 = a then 1 else 0) - if e.2 = a then 1 else 0) *
          ((if s = .inl c then 1 else 0) - if s = .inl c' then 1 else 0) := by
      intro e
      have sw : ∀ b : T ⊕ N.F, (if a = b then (1 : ℤ) else 0) = if b = a then 1 else 0 := by
        intro b
        by_cases h : a = b
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      rw [← sw, ← sw]
      rfl
    rw [sum_congr rfl fun e _ => e1 e, ← sum_mul, sum_sub_distrib, sum_boole, sum_boole]
    rcases s with s | s
    · rcases a with t | v
      · rw [(h1 t).1, (h1 t).2]
        change _ = f t * _
        simp only [Sum.inl.injEq]
        congr 1
        rcases hf t with h | h | h <;> rw [h] <;> norm_num
      · rw [(h2 v).1, sub_self, zero_mul]; rfl
    · exact s.elim
  · intro r hr t s
    obtain ⟨e, he, rfl⟩ := mem_image.1 hr
    have cs : c' ≠ c := hc.symm
    constructor <;> intro h
    · rcases (arcR_pos N).1 h with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · have g2 := Sum.inl_injective g2
        subst g2
        change f t * ((if s = s then 1 else 0) - if s = c' then 1 else 0) = 1
        rw [out1 t e he g1, if_pos rfl, if_neg hc]; norm_num
      · have g2 := Sum.inl_injective g2
        subst g2
        change f t * ((if s = c then 1 else 0) - if s = s then 1 else 0) = 1
        rw [in1 t e he g1, if_pos rfl, if_neg cs]; norm_num
    · rcases (arcR_neg N).1 h with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · have g2 := Sum.inl_injective g2
        subst g2
        change f t * ((if s = c then 1 else 0) - if s = s then 1 else 0) = -1
        rw [out1 t e he g1, if_pos rfl, if_neg cs]; norm_num
      · have g2 := Sum.inl_injective g2
        subst g2
        change f t * ((if s = s then 1 else 0) - if s = c' then 1 else 0) = -1
        rw [in1 t e he g1, if_pos rfl, if_neg hc]; norm_num

theorem transfer_gz {f : T → ℤ} (hf : ∀ t, f t = -1 ∨ f t = 0 ∨ f t = 1) (h0 : ∑ t, f t = 0) (hp : ∀ t, f t = 1 → Pp t)
    (hn : ∀ t, f t = -1 → Pn t) : (transfer N c c' hc Pp Pn).Gz (trE f c c') := transfer_gz_aux N hc hf h0 hp hn

/-- A row is used at most `C` times. -/
lemma trL_count {p : Rect (T ⊕ N.F) (K ⊕ Empty) → Prop} [DecidablePred p] (a : T ⊕ N.F)
    (h : ∀ e, p (arcR N c c' e) → e.1 = a ∨ e.2 = a) : (((trL N c c' Pp Pn).filter p).card : ℝ) ≤ C := by
  refine le_trans ?_ (N.deg a)
  refine Nat.cast_le.2 (le_trans (card_le_card fun r hr => ?_) (card_image_le (f := arcR N c c')))
  obtain ⟨h1, h2⟩ := mem_filter.1 hr
  obtain ⟨e, he, -, rfl⟩ := (mem_trL N).1 h1
  exact mem_image_of_mem _ (mem_filter.2 ⟨he, h e h2⟩)

lemma trL_card : ((trL N c c' Pp Pn).card : ℝ) ≤ M := by
  refine (Nat.cast_le.2 (le_trans (card_le_card fun r hr => ?_) (card_image_le (s := N.A) (f := arcR N c c')))).trans N.card
  obtain ⟨e, he, -, rfl⟩ := (mem_trL N).1 hr
  exact mem_image_of_mem _ he

lemma transfer_uses (a : T ⊕ N.F) (s : K ⊕ Empty) : (uses (trL N c c' Pp Pn) (a, s) : ℝ) ≤ C :=
  trL_count N a fun e h => by
    rcases h with h | h
    · rcases (arcR_pos N).1 h with h | h
      exacts [Or.inl h.1, Or.inr h.1]
    · rcases (arcR_neg N).1 h with h | h
      exacts [Or.inl h.1, Or.inr h.1]

lemma transfer_rows (a : T ⊕ N.F) : (rowUses (trL N c c' Pp Pn) a : ℝ) ≤ C := trL_count N a fun _ h => h

lemma transfer_zero {s : K} (h1 : s ≠ c) (h2 : s ≠ c') (a : T ⊕ N.F) :
    uses (trL N c c' Pp Pn) (a, .inl s) = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun r hr h => ?_)
  obtain ⟨e, he, -, rfl⟩ := (mem_trL N).1 hr
  rcases h with h | h
  · rcases (arcR_pos N).1 h with h | h
    exacts [h1 (Sum.inl_injective h.2), h2 (Sum.inl_injective h.2)]
  · rcases (arcR_neg N).1 h with h | h
    exacts [h2 (Sum.inl_injective h.2), h1 (Sum.inl_injective h.2)]

lemma transfer_zero' {s : K} (h1 : s ≠ c) (h2 : s ≠ c') : colUses (trL N c c' Pp Pn) (.inl s) = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun r hr h => ?_)
  obtain ⟨e, he, -, rfl⟩ := (mem_trL N).1 hr
  rcases h with h | h
  exacts [h1 (Sum.inl_injective h).symm, h2 (Sum.inl_injective h).symm]

theorem transfer_bd {B : ℝ} (hB : C ≤ B) (hM : 0 ≤ M) : (transfer N c c' hc Pp Pn).Bd C
    (fun p => if p.2 = c ∨ p.2 = c' then C else 0) (fun _ => C) (fun s => if s = c ∨ s = c' then M else 0) B M := by
  refine ⟨fun f s => transfer_uses N _ _, fun a y => y.elim, fun i x => ?_, fun i => transfer_rows N _,
    fun f => (transfer_rows N _).trans hB, fun x => ?_, fun y => y.elim, trL_card N⟩
  · split_ifs with h
    · exact transfer_uses N _ _
    · rw [not_or] at h
      change (uses (trL N c c' Pp Pn) (.inl i, .inl x) : ℝ) ≤ 0
      rw [transfer_zero N h.1 h.2 (.inl i), Nat.cast_zero]
  · split_ifs with h
    · exact (Nat.cast_le.2 (card_filter_le _ _)).trans (trL_card N)
    · rw [not_or] at h
      change (colUses (trL N c c' Pp Pn) (.inl x) : ℝ) ≤ 0
      rw [transfer_zero' N h.1 h.2, Nat.cast_zero]

lemma transfer_rf : (transfer N c c' hc Pp Pn).Rf C := fun f => transfer_rows N _

end Transfer

end Groups.Lists
