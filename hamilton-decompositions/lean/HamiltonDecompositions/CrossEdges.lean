module

public import HamiltonDecompositions.RowOne

/-!
# The edges which a new cell must avoid

`b` is a cell, `T` a set of other cells. `Eb A T b τ` is the set of the edges `(b, x) (b, y)` whose two vertices are joined
by an edge of a cell of `T` crossed with `b`. This file counts them in terms of the sets `Wc A c b ε ε'` of edges of the
cell `c`, and bounds its degrees and its intersection with a matching.
-/

@[expose] public section

namespace HamiltonDecompositions.Crs

open Finset Equiv
open OneFactorizations (regs)
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff Om mem_Om)
open TwoFactorizations (mem_regs profiles degMats)
open TwoFactorizations.Cell (halfs mem_halfs cellsH card_fibre_halfs)
open HamiltonDecompositions.LH
open scoped Classical

noncomputable section

variable {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {L T : Finset (Ce k)} {τ : Ce k → Perm (Fin N × Fin 2)} {b c : Ce k}
  {σ : Perm (Fin N × Fin 2)}

/-! ## One cell inside a line -/

/-- The half-edges of the cell `b`. -/
def Bc (A : Fin N → Fin k → Fin k → Fin 3) (b : Ce k) : Finset (HE N k) := univ.filter fun p => p.1 = b ∧ p.2 ∈ cellsH A b

theorem mem_Bc {p : HE N k} : p ∈ Bc A b ↔ p.1 = b ∧ p.2 ∈ cellsH A b := by simp [Bc]

/-- A matching of the half-edges of `b`, among all the half-edges. -/
def lf (b : Ce k) (σ : Perm (Fin N × Fin 2)) : Perm (HE N k) := TL {b} fun _ => σ

theorem lf_apply (p : HE N k) : lf b σ p = (p.1, if p.1 = b then σ p.2 else p.2) := by
  unfold lf; rw [TL_apply]; simp only [mem_singleton]

theorem lf_mem (hσ : σ ∈ mOn (cellsH A b)) : lf b σ ∈ mOn (Bc A b) := by
  rw [mem_mOn]
  refine ⟨fun p => ?_, fun p => ?_⟩
  · rw [lf_apply, lf_apply]
    refine Prod.ext rfl ?_
    dsimp only
    split_ifs
    · exact inv_of_mem hσ _
    · rfl
  · rw [lf_apply, mem_Bc]
    by_cases hc : p.1 = b
    · rw [if_pos hc]
      exact ⟨fun h1 => ⟨hc, ((mem_mOn.1 hσ).2 p.2).1 fun e => h1 (Prod.ext rfl e)⟩,
        fun h1 e => ((mem_mOn.1 hσ).2 p.2).2 h1.2 (congrArg Prod.snd e)⟩
    · rw [if_neg hc]
      exact ⟨fun h1 => absurd rfl h1, fun h1 => absurd h1.1 hc⟩

theorem lf_inj {σ' : Perm (Fin N × Fin 2)} (h : lf b σ = lf b σ') : σ = σ' := by
  refine Equiv.ext fun x => ?_
  have := congrArg (fun g : Perm (HE N k) => (g (b, x)).2) h
  simpa [lf_apply] using this

theorem lf_surj {G : Perm (HE N k)} (hG : G ∈ mOn (Bc A b)) : ∃ σ ∈ mOn (cellsH A b), lf b σ = G := by
  have h1 : ∀ x, (G (b, x)).1 = b := by
    intro x
    by_cases hx : (b, x) ∈ Bc A b
    · exact (mem_Bc.1 (mOn_apply_mem hG hx)).1
    · rw [eq_of_notMem hG hx]
  have h2 : ∀ x, G (b, x) = (b, (G (b, x)).2) := fun x => Prod.ext (h1 x) rfl
  have hinv : Function.Involutive fun x => (G (b, x)).2 := by
    intro x
    dsimp only
    rw [← h2, inv_of_mem hG]
  refine ⟨hinv.toPerm _, ?_, ?_⟩
  · rw [mem_mOn]
    refine ⟨hinv, fun x => ?_⟩
    have h3 := (mem_mOn.1 hG).2 (b, x)
    rw [mem_Bc] at h3
    constructor
    · intro h4
      exact (h3.1 fun e => h4 (congrArg Prod.snd e)).2
    · intro h4 e
      refine h3.2 ⟨rfl, h4⟩ ?_
      rw [h2]; exact Prod.ext rfl e
  · refine Equiv.ext fun p => ?_
    rw [lf_apply]
    by_cases hp : p.1 = b
    · rw [if_pos hp]
      have : p = (b, p.2) := Prod.ext hp rfl
      conv_rhs => rw [this, h2]
      exact Prod.ext hp rfl
    · rw [if_neg hp, eq_of_notMem hG fun h => hp (mem_Bc.1 h).1]

/-- Counting the matchings of the cell among all the half-edges. -/
theorem card_lift (P : Perm (HE N k) → Prop) :
    ((mOn (cellsH A b)).filter fun σ => P (lf b σ)).card = ((mOn (Bc A b)).filter P).card := by
  refine card_bij (fun σ _ => lf b σ) (fun σ hσ => ?_) (fun σ _ σ' _ h => lf_inj h) fun G hG => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    exact mem_filter.2 ⟨lf_mem h1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hG
    obtain ⟨σ, hσ, rfl⟩ := lf_surj h1
    exact ⟨σ, mem_filter.2 ⟨hσ, h2⟩, rfl⟩

theorem card_Bc : (Bc A b).card = (cellsH A b).card := by
  refine card_bij' (fun p _ => p.2) (fun x _ => (b, x)) (fun p hp => (mem_Bc.1 hp).2) (fun x hx => mem_Bc.2 ⟨rfl, hx⟩)
    (fun p hp => Prod.ext (mem_Bc.1 hp).1.symm rfl) fun _ _ => rfl

theorem TL_update (hb : b ∈ L) : TL L (Function.update τ b σ) = lf b σ * TL (L.erase b) τ := by
  refine Equiv.ext fun p => ?_
  rw [Perm.mul_apply, TL_apply, TL_apply, lf_apply]
  refine Prod.ext rfl ?_
  dsimp only
  by_cases hp : p.1 = b
  · rw [if_pos (hp ▸ hb), if_pos hp, if_neg (by rw [mem_erase]; exact fun h => h.1 hp), hp, Function.update_self]
  · rw [if_neg hp, Function.update_of_ne hp]
    by_cases hL : p.1 ∈ L
    · rw [if_pos hL, if_pos (mem_erase.2 ⟨hp, hL⟩)]
    · rw [if_neg hL, if_neg fun h => hL (mem_erase.1 h).2]

theorem HL_erase (hb : b ∈ L) : HL A L \ Bc A b = HL A (L.erase b) := by
  ext p
  rw [mem_sdiff, mem_HL, mem_HL, mem_Bc, mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨fun e => h3 ⟨e, e ▸ h2⟩, h1⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h2, h3⟩, fun h => h1 h.1⟩

/-- The matching of the half-edges of `b` given by the rest of the line. -/
def Mr (A : Fin N → Fin k → Fin k → Fin 3) (L : Finset (Ce k)) (b : Ce k) (τ : Ce k → Perm (Fin N × Fin 2)) : Perm (HE N k) :=
  if h : ∃ hL : IsLine A L, ∃ M ∈ mOn (Bc A b), (∀ G ∈ mOn (Bc A b),
    One (HL A L) (VL hL) (G * TL (L.erase b) τ) ↔ One (Bc A b) M G) ∧ PM (VL hL) (TL (L.erase b) τ) (Bc A b) M then h.choose_spec.choose else 1

/-- It does not depend on the cells outside the rest of the line. -/
theorem Mr_congr {τ' : Ce k → Perm (Fin N × Fin 2)} (h : ∀ c ∈ L.erase b, τ c = τ' c) : Mr A L b τ = Mr A L b τ' := by
  have : TL (L.erase b) τ = TL (L.erase b) τ' := by
    refine Equiv.ext fun p => ?_
    rw [TL_apply, TL_apply]
    by_cases hp : p.1 ∈ L.erase b
    · rw [if_pos hp, if_pos hp, h _ hp]
    · rw [if_neg hp, if_neg hp]
  unfold Mr
  simp only [this]

theorem update_mem_Om (hτ : τ ∈ Om (cellsH A)) (hσ : σ ∈ mOn (cellsH A b)) : Function.update τ b σ ∈ Om (cellsH A) := by
  rw [mem_Om] at hτ ⊢
  intro c
  by_cases hc : c = b
  · subst hc; rw [Function.update_self]; exact hσ
  · rw [Function.update_of_ne hc]; exact hτ c

/-- **The rest of a line acts on the cell `b` as a matching.** -/
theorem rest_line (hN : 3 ≤ N) (hL : IsLine A L) (hb : b ∈ L) (hB : (cellsH A b).Nonempty) (hτ : τ ∈ Om (cellsH A)) :
    (∀ σ ∈ mOn (cellsH A b), projG L (Function.update τ b σ) ∉ hams N) ∨
      (Mr A L b τ ∈ mOn (Bc A b) ∧ (∀ σ ∈ mOn (cellsH A b),
        (projG L (Function.update τ b σ) ∈ hams N ↔ One (Bc A b) (Mr A L b τ) (lf b σ))) ∧
          PM (VL hL) (TL (L.erase b) τ) (Bc A b) (Mr A L b τ)) := by
  have hBne : (Bc A b).Nonempty := by obtain ⟨x, hx⟩ := hB; exact ⟨(b, x), mem_Bc.2 ⟨rfl, hx⟩⟩
  have hsub : Bc A b ⊆ HL A L := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_Bc.1 hp
    exact mem_HL.2 ⟨h1 ▸ hb, h1 ▸ h2⟩
  have hG : TL (L.erase b) τ ∈ mOn (HL A L \ Bc A b) := by rw [HL_erase hb]; exact TL_mem hτ
  have key : ∀ σ ∈ mOn (cellsH A b), projG L (Function.update τ b σ) ∈ hams N ↔
      One (HL A L) (VL hL) (lf b σ * TL (L.erase b) τ) := by
    intro σ hσ
    rw [hc_iff hN hL (update_mem_Om hτ hσ), TL_update hb]
  rcases contract hBne _ _ _ _ hsub rfl (VL_mem hL) hG with h | h
  · left
    intro σ hσ hc
    exact h _ (lf_mem hσ) ((key σ hσ).1 hc)
  · right
    have h' : ∃ hL : IsLine A L, ∃ M ∈ mOn (Bc A b), (∀ G ∈ mOn (Bc A b),
        One (HL A L) (VL hL) (G * TL (L.erase b) τ) ↔ One (Bc A b) M G) ∧ PM (VL hL) (TL (L.erase b) τ) (Bc A b) M := ⟨hL, h⟩
    have e : Mr A L b τ = h'.choose_spec.choose := by unfold Mr; rw [dif_pos h']
    have hs := h'.choose_spec.choose_spec
    rw [← e] at hs
    exact ⟨hs.1, fun σ hσ => (key σ hσ).trans (hs.2.1 _ (lf_mem hσ)), hs.2.2⟩

/-! ## Collisions -/

/-- The two cells are in different rows and in different columns. -/
def Cross (c b : Ce k) : Prop := (ofLex c).1 ≠ (ofLex b).1 ∧ (ofLex c).2 ≠ (ofLex b).2

/-- No collision between two cells of `T`. -/
def NC (A : Fin N → Fin k → Fin k → Fin 3) (T : Finset (Ce k)) (τ : Ce k → Perm (Fin N × Fin 2)) : Prop :=
  ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → ∀ x ∈ cellsH A c, ∀ x' ∈ cellsH A c', x.1 = x'.1 → (τ c x).1 ≠ (τ c' x').1

/-- In a line which is a Hamilton cycle there is no loop and no repeated edge. -/
theorem line_simple (hN : 3 ≤ N) (hL : IsLine A L) (hτ : τ ∈ Om (cellsH A)) (h : projG L τ ∈ hams N) {c c' : Ce k}
    (hc : c ∈ L) (hc' : c' ∈ L) {x x' : Fin N × Fin 2} (hx : x ∈ cellsH A c) (hx' : x' ∈ cellsH A c') :
    (τ c x).1 ≠ x.1 ∧ (x.1 = x'.1 → (τ c x).1 = (τ c' x').1 → c = c' ∧ x = x') := by
  have h1 := (hc_iff hN hL hτ).1 h
  have hp : (c, x) ∈ HL A L := mem_HL.2 ⟨hc, hx⟩
  have hp' : (c', x') ∈ HL A L := mem_HL.2 ⟨hc', hx'⟩
  obtain ⟨s1, s2⟩ := one_simple hN hL hτ h1 hp
  have e1 : (TL L τ (c, x)).2 = τ c x := by rw [TL_apply]; exact if_pos hc
  have e2 : (TL L τ (c', x')).2 = τ c' x' := by rw [TL_apply]; exact if_pos hc'
  refine ⟨by rw [← e1]; exact s1, fun h2 h3 => ?_⟩
  rcases oh_unique hL hp hp' h2.symm with h4 | h4
  · rw [Prod.mk.injEq] at h4; exact ⟨h4.1.symm, h4.2.symm⟩
  · exfalso
    rw [← h4, e1, e2] at s2
    exact s2 h3.symm

/-! ## The edges to avoid -/

/-- The edges of the cell `b` whose vertices are joined in a cell of `T` crossed with `b`. -/
def Eb (A : Fin N → Fin k → Fin k → Fin 3) (T : Finset (Ce k)) (b : Ce k) (τ : Ce k → Perm (Fin N × Fin 2)) :
    Finset (HE N k × HE N k) :=
  univ.filter fun e => e.1 ∈ Bc A b ∧ e.2 ∈ Bc A b ∧ e.1.2.1 < e.2.2.1 ∧
    ∃ c ∈ T, Cross c b ∧ ∃ ε : Fin 2, (τ c (e.1.2.1, ε)).1 = e.2.2.1

theorem mem_Eb {e : HE N k × HE N k} : e ∈ Eb A T b τ ↔ e.1 ∈ Bc A b ∧ e.2 ∈ Bc A b ∧ e.1.2.1 < e.2.2.1 ∧
    ∃ c ∈ T, Cross c b ∧ ∃ ε : Fin 2, (τ c (e.1.2.1, ε)).1 = e.2.2.1 := by simp [Eb]

theorem Eb_orient : Orient (Eb A T b τ) := by
  intro e he
  have h := (mem_Eb.1 he).2.2.1
  exact ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, fun h' => lt_asymm h (mem_Eb.1 h').2.2.1⟩

theorem Ein_Eb : Ein (Eb A T b τ) (Bc A b) = Eb A T b τ :=
  filter_true_of_mem fun e he => ⟨(mem_Eb.1 he).1, (mem_Eb.1 he).2.1⟩

theorem Eb_deg (hτ : τ ∈ Om (cellsH A)) (z : HE N k) :
    ((Eb A T b τ).filter fun e => e.1 = z ∨ e.2 = z).card ≤ 8 * Fintype.card (Ce k) := by
  have hinv : ∀ c x, τ c (τ c x) = x := fun c => inv_of_mem (mem_Om.1 hτ c)
  have sub : (Eb A T b τ).filter (fun e => e.1 = z ∨ e.2 = z) ⊆
      (univ : Finset (Ce k × Fin 2 × Fin 2 × Fin 2)).image fun t =>
        if t.2.2.2 = 0 then (z, (b, ((τ t.1 (z.2.1, t.2.1)).1, t.2.2.1)))
        else ((b, ((τ t.1 (z.2.1, t.2.1)).1, t.2.2.1)), z) := by
    intro e he
    obtain ⟨he, hz⟩ := mem_filter.1 he
    obtain ⟨h1, h2, _, c, _, _, ε, h3⟩ := mem_Eb.1 he
    rw [mem_image]
    rcases hz with rfl | rfl
    · refine ⟨(c, ε, e.2.2.2, 0), mem_univ _, ?_⟩
      rw [if_pos rfl]
      dsimp only
      rw [h3]
      exact Prod.ext rfl (Prod.ext (mem_Bc.1 h2).1.symm rfl)
    · refine ⟨(c, (τ c (e.1.2.1, ε)).2, e.1.2.2, 1), mem_univ _, ?_⟩
      rw [if_neg (show ¬(1 : Fin 2) = 0 by decide)]
      dsimp only
      have : ((e.2.2.1, (τ c (e.1.2.1, ε)).2) : Fin N × Fin 2) = τ c (e.1.2.1, ε) := Prod.ext h3.symm rfl
      rw [this, hinv]
      exact Prod.ext (Prod.ext (mem_Bc.1 h1).1.symm rfl) rfl
  refine (card_le_card sub).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The edges of the cell `c` between the vertices joined by `M` in the cell `b`. -/
def E2 (A : Fin N → Fin k → Fin k → Fin 3) (M : Perm (HE N k)) (b c : Ce k) :
    Finset ((Fin N × Fin 2) × (Fin N × Fin 2)) :=
  univ.filter fun e => e.1 ∈ cellsH A c ∧ e.2 ∈ cellsH A c ∧ e.1.1 < e.2.1 ∧ ∃ ε : Fin 2, (M (b, (e.1.1, ε))).2.1 = e.2.1

theorem mem_E2 {M : Perm (HE N k)} {e : (Fin N × Fin 2) × (Fin N × Fin 2)} : e ∈ E2 A M b c ↔
    e.1 ∈ cellsH A c ∧ e.2 ∈ cellsH A c ∧ e.1.1 < e.2.1 ∧ ∃ ε : Fin 2, (M (b, (e.1.1, ε))).2.1 = e.2.1 := by simp [E2]

theorem E2_orient {M : Perm (HE N k)} : Orient (E2 A M b c) := by
  intro e he
  have h := (mem_E2.1 he).2.2.1
  exact ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, fun h' => lt_asymm h (mem_E2.1 h').2.2.1⟩

theorem E2_card (M : Perm (HE N k)) : (Ein (E2 A M b c) (cellsH A c)).card ≤ 4 * (cellsH A c).card := by
  have sub : Ein (E2 A M b c) (cellsH A c) ⊆ (cellsH A c ×ˢ (univ : Finset (Fin 2 × Fin 2))).image fun t =>
      (t.1, ((M (b, (t.1.1, t.2.1))).2.1, t.2.2)) := by
    intro e he
    obtain ⟨h1, _, _, ε, h2⟩ := mem_E2.1 (mem_filter.1 he).1
    exact mem_image.2 ⟨(e.1, (ε, e.2.2)), mem_product.2 ⟨h1, mem_univ _⟩, Prod.ext rfl (Prod.ext h2 rfl)⟩
  refine (card_le_card sub).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin]; ring

/-- The edges to avoid which are in a matching `M`. -/
theorem Eb_inter_le (hτ : τ ∈ Om (cellsH A)) (M : Perm (HE N k)) :
    ((Eb A T b τ).filter fun e => M e.1 = e.2).card ≤
      ∑ c ∈ T.filter fun c => Cross c b, 2 * Xe (E2 A M b c) (cellsH A c) (τ c) := by
  have sub : (Eb A T b τ).filter (fun e => M e.1 = e.2) ⊆ (T.filter fun c => Cross c b).biUnion fun c =>
      (((E2 A M b c).filter fun e => e.1 ∈ cellsH A c ∧ τ c e.1 = e.2) ×ˢ (univ : Finset (Fin 2))).image fun t =>
        ((b, (t.1.1.1, t.2)), M (b, (t.1.1.1, t.2))) := by
    intro e he
    obtain ⟨he, hM⟩ := mem_filter.1 he
    obtain ⟨h1, h2, h3, c, hcT, hcb, ε, h4⟩ := mem_Eb.1 he
    rw [mem_biUnion]
    refine ⟨c, mem_filter.2 ⟨hcT, hcb⟩, mem_image.2 ⟨(((e.1.2.1, ε), τ c (e.1.2.1, ε)), e.1.2.2), ?_, ?_⟩⟩
    · have hx : (e.1.2.1, ε) ∈ cellsH A c := by
        by_contra hx
        rw [eq_of_notMem (mem_Om.1 hτ c) hx] at h4
        exact h3.ne h4
      refine mem_product.2 ⟨mem_filter.2 ⟨mem_E2.2 ⟨hx, mOn_apply_mem (mem_Om.1 hτ c) hx, by rw [h4]; exact h3, e.1.2.2, ?_⟩,
        hx, rfl⟩, mem_univ _⟩
      have : ((b, (e.1.2.1, e.1.2.2)) : HE N k) = e.1 := Prod.ext (mem_Bc.1 h1).1.symm rfl
      dsimp only
      rw [this, hM, h4]
    · have : ((b, (e.1.2.1, e.1.2.2)) : HE N k) = e.1 := Prod.ext (mem_Bc.1 h1).1.symm rfl
      dsimp only
      rw [this, hM]
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun c _ => card_image_le.trans (le_of_eq ?_)))
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]; rfl

/-! ## The number of the edges to avoid -/

/-- The edges of the cell `c` whose vertices have the half-edges `ε`, `ε'` in the cell `b`. -/
def Wc (A : Fin N → Fin k → Fin k → Fin 3) (c b : Ce k) (ε : Fin 2 × Fin 2) : Finset ((Fin N × Fin 2) × (Fin N × Fin 2)) :=
  univ.filter fun e => (e.1 ∈ cellsH A c ∧ e.2 ∈ cellsH A c ∧ e.1.1 < e.2.1) ∧
    (e.1.1, ε.1) ∈ cellsH A b ∧ (e.2.1, ε.2) ∈ cellsH A b

/-- The other edges of the cell `c`. -/
def Wc' (A : Fin N → Fin k → Fin k → Fin 3) (c b : Ce k) (ε : Fin 2 × Fin 2) : Finset ((Fin N × Fin 2) × (Fin N × Fin 2)) :=
  univ.filter fun e => (e.1 ∈ cellsH A c ∧ e.2 ∈ cellsH A c ∧ e.1.1 < e.2.1) ∧
    ¬((e.1.1, ε.1) ∈ cellsH A b ∧ (e.2.1, ε.2) ∈ cellsH A b)

variable {ε : Fin 2 × Fin 2}

theorem mem_Wc {e : (Fin N × Fin 2) × (Fin N × Fin 2)} : e ∈ Wc A c b ε ↔
    (e.1 ∈ cellsH A c ∧ e.2 ∈ cellsH A c ∧ e.1.1 < e.2.1) ∧ (e.1.1, ε.1) ∈ cellsH A b ∧ (e.2.1, ε.2) ∈ cellsH A b := by
  simp [Wc]

theorem mem_Wc' {e : (Fin N × Fin 2) × (Fin N × Fin 2)} : e ∈ Wc' A c b ε ↔
    (e.1 ∈ cellsH A c ∧ e.2 ∈ cellsH A c ∧ e.1.1 < e.2.1) ∧ ¬((e.1.1, ε.1) ∈ cellsH A b ∧ (e.2.1, ε.2) ∈ cellsH A b) := by
  unfold Wc'; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem orient_of_lt {E : Finset ((Fin N × Fin 2) × (Fin N × Fin 2))} (h : ∀ e ∈ E, e.1.1 < e.2.1) : Orient E :=
  fun e he => ⟨fun h' => by have := h e he; rw [h'] at this; exact lt_irrefl _ this, fun h' => lt_asymm (h e he) (h _ h')⟩

theorem Wc_orient : Orient (Wc A c b ε) := orient_of_lt fun e he => (mem_Wc.1 he).1.2.2
theorem Wc'_orient : Orient (Wc' A c b ε) := orient_of_lt fun e he => (mem_Wc'.1 he).1.2.2

theorem Ein_Wc : Ein (Wc A c b ε) (cellsH A c) = Wc A c b ε :=
  filter_true_of_mem fun e he => ⟨(mem_Wc.1 he).1.1, (mem_Wc.1 he).1.2.1⟩
theorem Ein_Wc' : Ein (Wc' A c b ε) (cellsH A c) = Wc' A c b ε :=
  filter_true_of_mem fun e he => ⟨(mem_Wc'.1 he).1.1, (mem_Wc'.1 he).1.2.1⟩

/-- All the edges of the cell `c`. -/
theorem Wc_total : 2 * ((Wc A c b ε).card + (Wc' A c b ε).card) ≤ (cellsH A c).card ^ 2 := by
  set P := (cellsH A c ×ˢ cellsH A c).filter fun e => e.1.1 < e.2.1 with hP
  have h1 : (Wc A c b ε).card + (Wc' A c b ε).card = P.card := by
    have h := card_filter_add_card_filter_not (s := P) fun e => (e.1.1, ε.1) ∈ cellsH A b ∧ (e.2.1, ε.2) ∈ cellsH A b
    rw [← h]
    congr 2 <;> ext e
    · rw [mem_Wc, mem_filter, hP, mem_filter, mem_product]; tauto
    · rw [mem_Wc', mem_filter, hP, mem_filter, mem_product]; tauto
  set P' := (cellsH A c ×ˢ cellsH A c).filter fun e => e.2.1 < e.1.1 with hP'
  have h2 : P.card = P'.card := card_equiv (Equiv.prodComm _ _) fun e => by
    rw [hP, hP', mem_filter, mem_filter, mem_product, mem_product]; exact ⟨fun h => ⟨⟨h.1.2, h.1.1⟩, h.2⟩, fun h => ⟨⟨h.1.2, h.1.1⟩, h.2⟩⟩
  have h3 : P.card + P'.card ≤ (cellsH A c ×ˢ cellsH A c).card := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · rw [Finset.disjoint_left]
      intro e he he'
      exact lt_asymm (mem_filter.1 he).2 (mem_filter.1 he').2
  rw [card_product] at h3
  rw [h1, sq]; omega

/-- A matching without loop has `#S / 2` edges. -/
theorem Wc_count (hσ : σ ∈ mOn (cellsH A c)) (hloop : ∀ x ∈ cellsH A c, (σ x).1 ≠ x.1) :
    2 * (Xe (Wc A c b ε) (cellsH A c) σ + Xe (Wc' A c b ε) (cellsH A c) σ) = (cellsH A c).card := by
  set S := cellsH A c with hS
  set P := S.filter fun x => x.1 < (σ x).1 with hP
  have h1 : Xe (Wc A c b ε) S σ + Xe (Wc' A c b ε) S σ = P.card := by
    have h := card_filter_add_card_filter_not (s := P) fun x => (x.1, ε.1) ∈ cellsH A b ∧ ((σ x).1, ε.2) ∈ cellsH A b
    rw [← h]
    have key : ∀ (E : Finset ((Fin N × Fin 2) × (Fin N × Fin 2))) (X : Finset (Fin N × Fin 2)),
        (∀ x, x ∈ X ↔ x ∈ S ∧ (x, σ x) ∈ E) → Xe E S σ = X.card := by
      intro E X hX
      unfold Xe
      refine card_bij' (fun e _ => e.1) (fun x _ => (x, σ x)) (fun e he => ?_) (fun x hx => ?_) (fun e he => ?_) fun _ _ => rfl
      · obtain ⟨g1, g2, g3⟩ := mem_filter.1 he
        rw [hX, g3]; exact ⟨g2, g1⟩
      · obtain ⟨g1, g2⟩ := (hX x).1 hx
        exact mem_filter.2 ⟨g2, g1, rfl⟩
      · obtain ⟨g1, g2, g3⟩ := mem_filter.1 he
        exact Prod.ext rfl g3
    congr 1 <;> refine key _ _ fun x => ?_
    · rw [mem_Wc, mem_filter, hP, mem_filter]
      exact ⟨fun h => ⟨h.1.1, ⟨h.1.1, mOn_apply_mem hσ h.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.1, h.2.1.2.2⟩, h.2.2⟩⟩
    · rw [mem_Wc', mem_filter, hP, mem_filter]
      exact ⟨fun h => ⟨h.1.1, ⟨h.1.1, mOn_apply_mem hσ h.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.1, h.2.1.2.2⟩, h.2.2⟩⟩
  rw [h1]
  have h2 : P.card = (S.filter fun x => ¬x.1 < (σ x).1).card := by
    refine card_bij' (fun x _ => σ x) (fun x _ => σ x) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => inv_of_mem hσ x)
      fun x _ => inv_of_mem hσ x
    · obtain ⟨g1, g2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mOn_apply_mem hσ g1, by rw [inv_of_mem hσ]; exact not_lt.2 g2.le⟩
    · obtain ⟨g1, g2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mOn_apply_mem hσ g1, ?_⟩
      rw [inv_of_mem hσ]
      exact lt_of_le_of_ne (not_lt.1 g2) (hloop x g1)
  have h3 := card_filter_add_card_filter_not (s := S) fun x => x.1 < (σ x).1
  rw [← hP] at h3
  omega

/-- **The number of the edges to avoid**, when the cells of `T` crossed with `b` have no repeated edge. -/
theorem card_Eb (hτ : τ ∈ Om (cellsH A))
    (h : ∀ c ∈ T, Cross c b → ∀ c' ∈ T, Cross c' b → ∀ x ∈ cellsH A c, ∀ x' ∈ cellsH A c', x.1 = x'.1 →
      (τ c x).1 = (τ c' x').1 → c = c' ∧ x = x') :
    (Eb A T b τ).card = ∑ c ∈ T.filter fun c => Cross c b, ∑ ε : Fin 2 × Fin 2, Xe (Wc A c b ε) (cellsH A c) (τ c) := by
  have e1 : ∀ c, ∑ ε : Fin 2 × Fin 2, Xe (Wc A c b ε) (cellsH A c) (τ c) =
      ((univ : Finset (Fin 2 × Fin 2)).sigma fun ε => (Wc A c b ε).filter fun e => e.1 ∈ cellsH A c ∧ τ c e.1 = e.2).card := by
    intro c; rw [card_sigma]; rfl
  simp only [e1]
  rw [← card_sigma]
  symm
  refine card_bij (fun z _ => ((b, (z.2.2.1.1, z.2.1.1)), (b, (z.2.2.2.1, z.2.1.2)))) (fun z hz => ?_)
    (fun z hz z' hz' e => ?_) fun e he => ?_
  · obtain ⟨c, ε, e⟩ := z
    simp only [mem_sigma, mem_univ, true_and] at hz
    obtain ⟨hc, he⟩ := hz
    obtain ⟨hcT, hcb⟩ := mem_filter.1 hc
    obtain ⟨he, _, h2⟩ := mem_filter.1 he
    obtain ⟨⟨m1, m2, m3⟩, m4, m5⟩ := mem_Wc.1 he
    refine mem_Eb.2 ⟨mem_Bc.2 ⟨rfl, m4⟩, mem_Bc.2 ⟨rfl, m5⟩, m3, c, hcT, hcb, e.1.2, ?_⟩
    dsimp only
    rw [← h2]
  · obtain ⟨c, ε, e⟩ := z
    obtain ⟨c', ε', e'⟩ := z'
    simp only [mem_sigma, mem_univ, true_and] at hz hz'
    obtain ⟨hcT, hcb⟩ := mem_filter.1 hz.1
    obtain ⟨hcT', hcb'⟩ := mem_filter.1 hz'.1
    obtain ⟨_, h1, h2⟩ := mem_filter.1 hz.2
    obtain ⟨_, h1', h2'⟩ := mem_filter.1 hz'.2
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := e
    obtain ⟨rfl, g2⟩ := h c hcT hcb c' hcT' hcb' e.1 h1 e'.1 h1' a1 (by rw [h2, h2', a3])
    have g3 : e = e' := Prod.ext g2 (by rw [← h2, ← h2', g2])
    have g4 : ε = ε' := Prod.ext a2 a4
    subst g3; subst g4; rfl
  · obtain ⟨h1, h2, h3, c, hcT, hcb, ε, h4⟩ := mem_Eb.1 he
    have hx : (e.1.2.1, ε) ∈ cellsH A c := by
      by_contra hx
      rw [eq_of_notMem (mem_Om.1 hτ c) hx] at h4
      exact h3.ne h4
    refine ⟨⟨c, (e.1.2.2, e.2.2.2), ((e.1.2.1, ε), τ c (e.1.2.1, ε))⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_univ, true_and]
      refine ⟨mem_filter.2 ⟨hcT, hcb⟩, mem_filter.2 ⟨mem_Wc.2 ⟨⟨hx, mOn_apply_mem (mem_Om.1 hτ c) hx, ?_⟩, ?_, ?_⟩, hx, rfl⟩⟩
      · dsimp only; rw [h4]; exact h3
      · exact (mem_Bc.1 h1).2
      · dsimp only; rw [h4]; exact (mem_Bc.1 h2).2
    · dsimp only
      rw [h4]
      exact Prod.ext (Prod.ext (mem_Bc.1 h1).1.symm rfl) (Prod.ext (mem_Bc.1 h2).1.symm rfl)

/-- The number of all the possible edges. -/
theorem sum_Wc (A : Fin N → Fin k → Fin k → Fin 3) (c b : Ce k) :
    (2 : ℝ) * ∑ ε : Fin 2 × Fin 2, ((Wc A c b ε).card : ℝ) =
      (∑ v, ((A v (ofLex c).1 (ofLex c).2).val * (A v (ofLex b).1 (ofLex b).2).val : ℝ)) ^ 2 -
        ∑ v, ((A v (ofLex c).1 (ofLex c).2).val * (A v (ofLex b).1 (ofLex b).2).val : ℝ) ^ 2 := by
  rw [← TwoFactorizations.Cell.sum_lt]
  congr 1
  set da : Fin N → ℕ := fun v => (A v (ofLex c).1 (ofLex c).2).val
  set dc : Fin N → ℕ := fun v => (A v (ofLex b).1 (ofLex b).2).val
  have ca : ∀ v, (univ.filter fun ε : Fin 2 => (v, ε) ∈ cellsH A c).card = da v := card_fibre_halfs fun v => by omega
  have cc : ∀ v, (univ.filter fun ε : Fin 2 => (v, ε) ∈ cellsH A b).card = dc v := card_fibre_halfs fun v => by omega
  have h : ∑ ε : Fin 2 × Fin 2, (Wc A c b ε).card =
      ((univ.filter fun p : Fin N × Fin N => p.1 < p.2).sigma fun p =>
        ((univ.filter fun ε : Fin 2 => (p.1, ε) ∈ cellsH A c) ×ˢ (univ.filter fun ε : Fin 2 => (p.2, ε) ∈ cellsH A c)) ×ˢ
          ((univ.filter fun ε : Fin 2 => (p.1, ε) ∈ cellsH A b) ×ˢ
            (univ.filter fun ε : Fin 2 => (p.2, ε) ∈ cellsH A b))).card := by
    rw [← card_sigma]
    refine card_bij' (fun t _ => ⟨(t.2.1.1, t.2.2.1), (t.2.1.2, t.2.2.2), t.1⟩)
      (fun z _ => ⟨z.2.2, ((z.1.1, z.2.1.1), (z.1.2, z.2.1.2))⟩)
      (fun t ht => ?_) (fun z hz => ?_) (fun t _ => rfl) (fun z _ => rfl)
    · obtain ⟨ε, e⟩ := t
      simp only [mem_sigma, mem_univ, true_and] at ht
      obtain ⟨⟨m1, m2, m3⟩, m4, m5⟩ := mem_Wc.1 ht
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_product]
      exact ⟨m3, ⟨m1, m2⟩, m4, m5⟩
    · obtain ⟨⟨u, v⟩, ⟨ε1, ε2⟩, ε3, ε4⟩ := z
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_product] at hz
      obtain ⟨m1, ⟨m2, m3⟩, m4, m5⟩ := hz
      simp only [mem_sigma, mem_univ, true_and]
      exact mem_Wc.2 ⟨⟨m2, m3, m1⟩, m4, m5⟩
  rw [← Nat.cast_sum, h, card_sigma]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  rw [card_product, card_product, card_product, ca, ca, cc, cc]
  push_cast
  ring

end

end HamiltonDecompositions.Crs
