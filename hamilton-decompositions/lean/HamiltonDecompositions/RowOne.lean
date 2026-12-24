module

public import HamiltonDecompositions.CrossTail
public import HamiltonDecompositions.SmallBlockTwin
public import HamiltonDecompositions.HamSwitch

/-!
# A line of the configuration model is a Hamilton cycle iff it is one cycle of half-edges

A line `L` (a row or a column) is a set of cells in which every vertex has exactly two half-edges. `HL A L` is the set of
the half-edges of the line, `VL` the matching of the two half-edges of every vertex, `TL τ` the union of the matchings
of the cells. Then `projG L τ` is a Hamilton cycle iff `VL ∪ TL τ` is one cycle (`hc_iff`). Given the other cells of the
line, this is equivalent to `One B M σ` for a fixed matching `M` of the half-edges of the cell (`rest_line`).
-/

@[expose] public section

namespace HamiltonDecompositions.Crs

open Finset Equiv
open OneFactorizations (regs)
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff Om mem_Om)
open TwoFactorizations (mem_regs profiles degMats)
open TwoFactorizations.Cell (halfs mem_halfs cellsH)
open HamiltonDecompositions.LH
open scoped Classical

noncomputable section

variable {N k : ℕ}

/-- The cells. -/
abbrev Ce (k : ℕ) := Fin k ×ₗ Fin k

/-- The half-edges, with their cells. -/
abbrev HE (N k : ℕ) := Ce k × (Fin N × Fin 2)

/-- The half-edges of the line `L`. -/
def HL (A : Fin N → Fin k → Fin k → Fin 3) (L : Finset (Ce k)) : Finset (HE N k) :=
  univ.filter fun p => p.1 ∈ L ∧ p.2 ∈ cellsH A p.1

/-- Every vertex has two half-edges in the line. -/
def IsLine (A : Fin N → Fin k → Fin k → Fin 3) (L : Finset (Ce k)) : Prop :=
  ∀ v : Fin N, ((HL A L).filter fun p => p.2.1 = v).card = 2

variable {A : Fin N → Fin k → Fin k → Fin 3} {L : Finset (Ce k)} {τ : Ce k → Perm (Fin N × Fin 2)}

theorem mem_HL {p : HE N k} : p ∈ HL A L ↔ p.1 ∈ L ∧ p.2 ∈ cellsH A p.1 := by simp [HL]

theorem card_line_fibre (hA : A ∈ profiles N k) (T : Finset (Ce k)) (v : Fin N) :
    ((HL A T).filter fun p => p.2.1 = v).card = ∑ c ∈ T, (A v (ofLex c).1 (ofLex c).2).val := by
  have h : ((HL A T).filter fun p => p.2.1 = v).card =
      ∑ c ∈ T, (((HL A T).filter fun p => p.2.1 = v).filter fun p => p.1 = c).card :=
    card_eq_sum_card_fiberwise fun p hp => (mem_HL.1 (mem_filter.1 hp).1).1
  rw [h]
  refine sum_congr rfl fun c hc => ?_
  have hle : (A v (ofLex c).1 (ofLex c).2).val ≤ 2 := by omega
  rw [← TwoFactorizations.Cell.card_fibre_halfs (a := fun v => (A v (ofLex c).1 (ofLex c).2).val)
    (fun v => by omega) v]
  refine card_bij (fun p _ => p.2.2) (fun p hp => ?_) (fun p hp q hq e => ?_) fun x hx => ?_
  · obtain ⟨hp, h2⟩ := mem_filter.1 hp
    obtain ⟨hp, h1⟩ := mem_filter.1 hp
    have := (mem_HL.1 hp).2
    rw [h2] at this
    subst h1
    exact mem_filter.2 ⟨mem_univ _, this⟩
  · obtain ⟨hp, h2⟩ := mem_filter.1 hp
    obtain ⟨hq, h2'⟩ := mem_filter.1 hq
    exact Prod.ext (h2.trans h2'.symm) (Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) e)
  · have h1 := (mem_filter.1 hx).2
    exact ⟨(c, (v, x)), mem_filter.2 ⟨mem_filter.2 ⟨mem_HL.2 ⟨hc, h1⟩, rfl⟩, rfl⟩, rfl⟩

/-- The rows. -/
def rowL (i : Fin k) : Finset (Ce k) := univ.filter fun c => (ofLex c).1 = i
/-- The columns. -/
def colL (j : Fin k) : Finset (Ce k) := univ.filter fun c => (ofLex c).2 = j

theorem isLine_row (hA : A ∈ profiles N k) (i : Fin k) : IsLine A (rowL i) := by
  intro v
  rw [card_line_fibre hA]
  have h := (mem_filter.1 (Fintype.mem_piFinset.1 hA v)).2.1 i
  rw [← h]
  refine sum_bij' (fun c _ => (ofLex c).2) (fun j _ => toLex (i, j)) (fun _ _ => mem_univ _)
    (fun j _ => mem_filter.2 ⟨mem_univ _, rfl⟩) (fun c hc => ?_) (fun _ _ => rfl) (fun c hc => ?_)
  · have := (mem_filter.1 hc).2
    rw [← this]; rfl
  · have := (mem_filter.1 hc).2
    rw [← this]

theorem isLine_col (hA : A ∈ profiles N k) (j : Fin k) : IsLine A (colL j) := by
  intro v
  rw [card_line_fibre hA]
  have h := (mem_filter.1 (Fintype.mem_piFinset.1 hA v)).2.2 j
  rw [← h]
  refine sum_bij' (fun c _ => (ofLex c).1) (fun i _ => toLex (i, j)) (fun _ _ => mem_univ _)
    (fun i _ => mem_filter.2 ⟨mem_univ _, rfl⟩) (fun c hc => ?_) (fun _ _ => rfl) (fun c hc => ?_)
  · have := (mem_filter.1 hc).2
    rw [← this]; rfl
  · have := (mem_filter.1 hc).2
    rw [← this]

/-! ## The two matchings of the line -/

/-- The other half-edge of the same vertex. -/
def oh (A : Fin N → Fin k → Fin k → Fin 3) (L : Finset (Ce k)) (p : HE N k) : HE N k :=
  if h : ∃ q ∈ HL A L, q ≠ p ∧ q.2.1 = p.2.1 ∧ p ∈ HL A L then h.choose else p

theorem oh_spec (hL : IsLine A L) {p : HE N k} (hp : p ∈ HL A L) :
    oh A L p ∈ HL A L ∧ oh A L p ≠ p ∧ (oh A L p).2.1 = p.2.1 := by
  have h : ∃ q ∈ HL A L, q ≠ p ∧ q.2.1 = p.2.1 ∧ p ∈ HL A L := by
    have h2 := hL p.2.1
    have hmem : p ∈ (HL A L).filter fun q => q.2.1 = p.2.1 := mem_filter.2 ⟨hp, rfl⟩
    have h1 : 1 < ((HL A L).filter fun q => q.2.1 = p.2.1).card := by omega
    obtain ⟨q, hq, hne⟩ := exists_mem_ne h1 p
    exact ⟨q, (mem_filter.1 hq).1, hne, (mem_filter.1 hq).2, hp⟩
  unfold oh
  rw [dif_pos h]
  exact ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩

theorem oh_out {p : HE N k} (hp : p ∉ HL A L) : oh A L p = p := by
  unfold oh; rw [dif_neg]; rintro ⟨q, _, _, _, h⟩; exact hp h

/-- Two half-edges of the line at the same vertex are equal or exchanged. -/
theorem oh_unique (hL : IsLine A L) {p q : HE N k} (hp : p ∈ HL A L) (hq : q ∈ HL A L) (h : q.2.1 = p.2.1) :
    q = p ∨ q = oh A L p := by
  obtain ⟨h1, h2, h3⟩ := oh_spec hL hp
  by_contra hc
  rw [not_or] at hc
  have h4 : ({p, oh A L p, q} : Finset (HE N k)) ⊆ (HL A L).filter fun q => q.2.1 = p.2.1 := by
    intro z hz
    rw [mem_insert, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [mem_filter.2 ⟨hp, rfl⟩, mem_filter.2 ⟨h1, h3⟩, mem_filter.2 ⟨hq, h⟩]
  have h5 := card_le_card h4
  rw [hL, card_insert_of_notMem (by rw [mem_insert, mem_singleton, not_or]; exact ⟨h2.symm, Ne.symm hc.1⟩),
    card_pair (Ne.symm hc.2)] at h5
  omega

theorem oh_oh (hL : IsLine A L) (p : HE N k) : oh A L (oh A L p) = p := by
  by_cases hp : p ∈ HL A L
  · obtain ⟨h1, h2, h3⟩ := oh_spec hL hp
    rcases oh_unique hL h1 hp h3.symm with h | h
    · exact absurd h.symm h2
    · exact h.symm
  · rw [oh_out hp, oh_out hp]

/-- The matching of the half-edges of the vertices. -/
def VL (hL : IsLine A L) : Perm (HE N k) := Function.Involutive.toPerm (oh A L) (oh_oh hL)

theorem VL_apply (hL : IsLine A L) (p : HE N k) : VL hL p = oh A L p := rfl

theorem VL_mem (hL : IsLine A L) : VL hL ∈ mOn (HL A L) := by
  rw [mem_mOn]
  refine ⟨oh_oh hL, fun p => ⟨fun h => ?_, fun h => (oh_spec hL h).2.1⟩⟩
  by_contra hc; exact h (oh_out hc)

/-- The union of the matchings of the cells of `L`. -/
def TL (L : Finset (Ce k)) (τ : Ce k → Perm (Fin N × Fin 2)) : Perm (HE N k) :=
  Equiv.prodShear (Equiv.refl _) fun c => if c ∈ L then τ c else 1

theorem TL_apply (p : HE N k) : TL L τ p = (p.1, if p.1 ∈ L then τ p.1 p.2 else p.2) := by
  unfold TL
  rw [Equiv.prodShear_apply]
  refine Prod.ext rfl ?_
  dsimp only
  split_ifs <;> rfl

theorem TL_mem (hτ : τ ∈ Om (cellsH A)) : TL L τ ∈ mOn (HL A L) := by
  have h := mem_Om.1 hτ
  rw [mem_mOn]
  refine ⟨fun p => ?_, fun p => ?_⟩
  · rw [TL_apply, TL_apply]
    refine Prod.ext rfl ?_
    dsimp only
    split_ifs
    · exact inv_of_mem (h _) _
    · rfl
  · rw [TL_apply, mem_HL]
    by_cases hc : p.1 ∈ L
    · rw [if_pos hc]
      constructor
      · intro h1
        refine ⟨hc, ((mem_mOn.1 (h p.1)).2 p.2).1 fun e => h1 (Prod.ext rfl e)⟩
      · rintro ⟨_, h1⟩ e
        exact ((mem_mOn.1 (h p.1)).2 p.2).2 h1 (congrArg Prod.snd e)
    · rw [if_neg hc]
      exact ⟨fun h1 => absurd rfl h1, fun h1 => absurd h1.1 hc⟩

/-! ## One cycle -/

/-- The edges of `projG`. -/
theorem projG_adj (hτ : τ ∈ Om (cellsH A)) (u v : Fin N) :
    (projG L τ).Adj u v ↔ u ≠ v ∧ ∃ p ∈ HL A L, p.2.1 = u ∧ (TL L τ p).2.1 = v := by
  have h := mem_Om.1 hτ
  have one : ∀ u v, u ≠ v → ((∃ c ∈ L, ∃ ε, (τ c (u, ε)).1 = v) ↔ ∃ p ∈ HL A L, p.2.1 = u ∧ (TL L τ p).2.1 = v) := by
    intro u v huv
    constructor
    · rintro ⟨c, hc, ε, e⟩
      have hx : (u, ε) ∈ cellsH A c := by
        by_contra hx
        rw [eq_of_notMem (h c) hx] at e
        exact huv e
      refine ⟨(c, (u, ε)), mem_HL.2 ⟨hc, hx⟩, rfl, ?_⟩
      rw [TL_apply]; dsimp only; rw [if_pos hc]; exact e
    · rintro ⟨⟨c, u', ε⟩, hp, rfl, e⟩
      have hc := (mem_HL.1 hp).1
      dsimp only at hc
      rw [TL_apply] at e; dsimp only at e; rw [if_pos hc] at e
      exact ⟨c, hc, ε, e⟩
  unfold projG
  rw [SimpleGraph.fromRel_adj]
  refine and_congr_right fun huv => ?_
  rw [one u v huv, one v u huv.symm, or_iff_left_of_imp]
  rintro ⟨p, hp, rfl, rfl⟩
  have hT := TL_mem (L := L) hτ
  exact ⟨TL L τ p, mOn_apply_mem hT hp, rfl, by rw [inv_of_mem hT]⟩

/-- In one cycle with at least three vertices there is no loop and no double edge. -/
theorem one_simple (hN : 3 ≤ N) (hL : IsLine A L) (hτ : τ ∈ Om (cellsH A)) (h : One (HL A L) (VL hL) (TL L τ))
    {p : HE N k} (hp : p ∈ HL A L) : (TL L τ p).2.1 ≠ p.2.1 ∧ (TL L τ (oh A L p)).2.1 ≠ (TL L τ p).2.1 := by
  have hT := TL_mem (L := L) hτ
  obtain ⟨o1, o2, o3⟩ := oh_spec hL hp
  have hTp := mOn_apply_mem hT hp
  -- a set of half-edges which contains a half-edge of every vertex has three elements
  have big : ∀ X : Finset (HE N k), X = HL A L → N ≤ (X.image fun p => p.2.1).card := by
    intro X hX
    have : (univ : Finset (Fin N)) ⊆ X.image fun p => p.2.1 := by
      intro v _
      have h2 := hL v
      obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < ((HL A L).filter fun p => p.2.1 = v).card)
      exact mem_image.2 ⟨q, hX ▸ (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩
    simpa using card_le_card this
  constructor
  · intro e
    have h1 : TL L τ p = oh A L p := by
      rcases oh_unique hL hp hTp e with h1 | h1
      · exact absurd h1 (ne_of_mem hT hp)
      · exact h1
    have h2 := big _ (h {p, oh A L p} (by
        intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      ⟨p, by simp⟩ (by
        intro z hz; rw [mem_insert, mem_singleton] at hz ⊢
        rw [VL_apply]
        rcases hz with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (oh_oh hL p)) (by
        intro z hz; rw [mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inr h1
        · left; rw [← h1]; exact inv_of_mem hT p))
    have h3 : ({p, oh A L p} : Finset (HE N k)).image (fun p => p.2.1) ⊆ {p.2.1} := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
      rw [mem_insert, mem_singleton] at hq
      rw [mem_singleton]
      rcases hq with rfl | rfl
      exacts [rfl, o3]
    have := card_le_card h3
    rw [card_singleton] at this
    omega
  · intro e
    have hTo := mOn_apply_mem hT o1
    have h1 : TL L τ (oh A L p) = oh A L (TL L τ p) := by
      rcases oh_unique hL hTp hTo e with h1 | h1
      · exact absurd ((TL L τ).injective h1) o2
      · exact h1
    set X : Finset (HE N k) := {p, oh A L p, TL L τ p, TL L τ (oh A L p)} with hX
    have hXm : ∀ z, z ∈ X ↔ z = p ∨ z = oh A L p ∨ z = TL L τ p ∨ z = TL L τ (oh A L p) := by
      intro z; rw [hX]; simp
    have h2 := big _ (h X (by
        intro z hz; rw [hXm] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
      ⟨p, (hXm p).2 (Or.inl rfl)⟩ (by
        intro z hz
        rw [hXm] at hz ⊢
        rw [VL_apply]
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (oh_oh hL p)
        · exact Or.inr (Or.inr (Or.inr h1.symm))
        · right; right; left; rw [h1]; exact oh_oh hL _) (by
        intro z hz
        rw [hXm] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl (inv_of_mem hT _)
        · exact Or.inr (Or.inl (inv_of_mem hT _))))
    have h3 : X.image (fun p => p.2.1) ⊆ {p.2.1, (TL L τ p).2.1} := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
      rw [hXm] at hq
      rw [mem_insert, mem_singleton]
      rcases hq with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inl o3, Or.inr rfl, Or.inr e]
    have := (card_le_card h3).trans card_le_two
    omega

/-- **A line is a Hamilton cycle iff its half-edges form one cycle.** -/
theorem hc_iff (hN : 3 ≤ N) (hL : IsLine A L) (hτ : τ ∈ Om (cellsH A)) :
    projG L τ ∈ hams N ↔ One (HL A L) (VL hL) (TL L τ) := by
  have hT := TL_mem (L := L) hτ
  have hne : ∀ v : Fin N, ∃ p ∈ HL A L, p.2.1 = v := by
    intro v
    have h2 := hL v
    obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < ((HL A L).filter fun p => p.2.1 = v).card)
    exact ⟨q, (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩
  constructor
  · intro h X hX hXne c1 c2
    obtain ⟨p, hp⟩ := hXne
    have hall : ∀ v, ∃ q ∈ X, q.2.1 = v := by
      intro v
      obtain ⟨w⟩ := (mem_hams.1 h).2.preconnected p.2.1 v
      have : ∀ (a b : Fin N), (projG L τ).Walk a b → (∃ q ∈ X, q.2.1 = a) → ∃ q ∈ X, q.2.1 = b := by
        intro a b w
        induction w with
        | nil => exact id
        | cons hab _ ih =>
          rintro ⟨q, hq, rfl⟩
          refine ih ?_
          obtain ⟨_, r, hr, h1, h2⟩ := (projG_adj hτ _ _).1 hab
          have hrX : r ∈ X := by
            rcases oh_unique hL (hX hq) hr h1 with h3 | h3
            · rw [h3]; exact hq
            · rw [h3]; exact c1 q hq
          exact ⟨_, c2 r hrX, h2⟩
      exact this _ _ w ⟨p, hp, rfl⟩
    refine Subset.antisymm hX fun q hq => ?_
    obtain ⟨r, hr, e⟩ := hall q.2.1
    rcases oh_unique hL (hX hr) hq e.symm with h3 | h3
    · rw [h3]; exact hr
    · rw [h3]; exact c1 r hr
  · intro h
    refine mem_hams.2 ⟨mem_regs.2 fun v => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hne v
      obtain ⟨o1, o2, o3⟩ := oh_spec hL hp
      obtain ⟨s1, s2⟩ := one_simple hN hL hτ h hp
      have s3 := (one_simple hN hL hτ h o1).1
      rw [o3] at s3
      have e : (univ.filter fun w => (projG L τ).Adj p.2.1 w) = {(TL L τ p).2.1, (TL L τ (oh A L p)).2.1} := by
        ext w
        rw [mem_filter, mem_insert, mem_singleton, projG_adj hτ]
        constructor
        · rintro ⟨_, _, q, hq, h1, rfl⟩
          rcases oh_unique hL hp hq h1 with h3 | h3
          · rw [h3]; exact Or.inl rfl
          · rw [h3]; exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨mem_univ _, s1.symm, p, hp, rfl, rfl⟩
          · exact ⟨mem_univ _, s3.symm, _, o1, o3, rfl⟩
      rw [e, card_pair s2.symm]
    · have hN' : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      refine ⟨fun a b => ?_⟩
      set X := (HL A L).filter fun p => (projG L τ).Reachable a p.2.1 with hX
      obtain ⟨p, hp, rfl⟩ := hne a
      have h1 := h X (filter_subset _ _) ⟨p, mem_filter.2 ⟨hp, SimpleGraph.Reachable.refl _⟩⟩
        (fun q hq => by
          obtain ⟨h1, h2⟩ := mem_filter.1 hq
          obtain ⟨o1, _, o3⟩ := oh_spec hL h1
          exact mem_filter.2 ⟨o1, by rw [VL_apply, o3]; exact h2⟩)
        (fun q hq => by
          obtain ⟨h1, h2⟩ := mem_filter.1 hq
          refine mem_filter.2 ⟨mOn_apply_mem hT h1, ?_⟩
          by_cases e : q.2.1 = (TL L τ q).2.1
          · rw [← e]; exact h2
          · exact h2.trans (SimpleGraph.Adj.reachable ((projG_adj hτ _ _).2 ⟨e, q, h1, rfl, rfl⟩)))
      obtain ⟨q, hq, rfl⟩ := hne b
      rw [← h1] at hq
      exact (mem_filter.1 hq).2

/-! ## The rest of a line -/

/-- The path `y, V (G y), …` ends at the first point `w` of `B`. -/
inductive Reach {α : Type} (V G : Perm α) (B : Finset α) : α → α → Prop
  | base {y : α} : V (G y) ∈ B → Reach V G B y (V (G y))
  | step {y w : α} : V (G y) ∉ B → Reach V G B (V (G y)) w → Reach V G B y w

/-- `M` joins the ends of the paths of `V ∪ G` outside `B`. -/
def PM {α : Type} (V G : Perm α) (B : Finset α) (M : Perm α) : Prop :=
  ∀ p ∈ B, (V p ∈ B ∧ M p = V p) ∨ (V p ∉ B ∧ Reach V G B (V p) (M p))

section del

variable {α : Type} [Fintype α] [DecidableEq α] {B S : Finset α} {V G M : Perm α} {v u : α}

/-- A path after the removal of the edge `v u` of `G` is a path before. -/
theorem Reach.of_del (hV : V ∈ mOn S) (hG : G ∈ mOn (S \ B)) (hv : v ∈ S \ B) (hGv : G v = u) (hVv : V v ≠ u) {y w : α}
    (h : Reach (del V v u) (swap v u * G) B y w) : y ∈ S \ B → y ≠ v → y ≠ u → Reach V G B y w := by
  obtain ⟨hvS, hvB⟩ := mem_sdiff.1 hv
  have huSB : u ∈ S \ B := hGv ▸ mOn_apply_mem hG hv
  obtain ⟨huS, huB⟩ := mem_sdiff.1 huSB
  have hvu : v ≠ u := by rw [← hGv]; exact (ne_of_mem hG hv).symm
  have hGu : G u = v := by rw [← hGv, inv_of_mem hG]
  have hVu : V u ≠ v := fun e => hVv (by rw [← e, inv_of_mem hV])
  have iV := inv_of_mem hV
  -- one step
  have key : ∀ y ∈ S \ B, y ≠ v → y ≠ u → (swap v u * G) y = G y ∧ G y ≠ v ∧ G y ≠ u := by
    intro y _ h1 h2
    refine ⟨by rw [rest_apply hG hGv, if_neg (not_or.2 ⟨h1, h2⟩)], fun e => h2 ?_, fun e => h1 ?_⟩
    · rw [← inv_of_mem hG y, e, hGv]
    · rw [← inv_of_mem hG y, e, hGu]
  have hVval : ∀ z, z ≠ v → z ≠ u → (z = V v ∧ del V v u z = V u) ∨ (z = V u ∧ del V v u z = V v) ∨ del V v u z = V z := by
    intro z h1 h2
    rw [del_apply hV hvS huS hvu hVv, if_neg (not_or.2 ⟨h1, h2⟩)]
    by_cases a1 : z = V v
    · rw [if_pos a1]; exact Or.inl ⟨a1, rfl⟩
    · rw [if_neg a1]
      by_cases a2 : z = V u
      · rw [if_pos a2]; exact Or.inr (Or.inl ⟨a2, rfl⟩)
      · rw [if_neg a2]; exact Or.inr (Or.inr rfl)
  induction h with
  | @base y hb =>
    intro hy h1 h2
    obtain ⟨g1, g2, g3⟩ := key y hy h1 h2
    rw [g1] at hb ⊢
    rcases hVval _ g2 g3 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | a2
    · rw [a2] at hb ⊢
      have e : V (G y) = v := by rw [a1, iV]
      refine Reach.step (by rw [e]; exact hvB) ?_
      rw [e]
      have := Reach.base (V := V) (G := G) (B := B) (y := v) (by rw [hGv]; exact hb)
      rwa [hGv] at this
    · rw [a2] at hb ⊢
      have e : V (G y) = u := by rw [a1, iV]
      refine Reach.step (by rw [e]; exact huB) ?_
      rw [e]
      have := Reach.base (V := V) (G := G) (B := B) (y := u) (by rw [hGu]; exact hb)
      rwa [hGu] at this
    · rw [a2] at hb ⊢
      exact Reach.base hb
  | @step y w hb _ ih =>
    intro hy h1 h2
    obtain ⟨g1, g2, g3⟩ := key y hy h1 h2
    rw [g1] at hb ih
    have hGy : G y ∈ S := (mem_sdiff.1 (mOn_apply_mem hG hy)).1
    rcases hVval _ g2 g3 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | a2
    · rw [a2] at hb ih
      have e : V (G y) = v := by rw [a1, iV]
      refine Reach.step (by rw [e]; exact hvB) ?_
      rw [e]
      refine Reach.step (by rw [hGv]; exact hb) ?_
      rw [hGv]
      exact ih (mem_sdiff.2 ⟨mOn_apply_mem hV huS, hb⟩) hVu (ne_of_mem hV huS)
    · rw [a2] at hb ih
      have e : V (G y) = u := by rw [a1, iV]
      refine Reach.step (by rw [e]; exact huB) ?_
      rw [e]
      refine Reach.step (by rw [hGu]; exact hb) ?_
      rw [hGu]
      exact ih (mem_sdiff.2 ⟨mOn_apply_mem hV hvS, hb⟩) (ne_of_mem hV hvS) hVv
    · rw [a2] at hb ih
      refine Reach.step hb (ih (mem_sdiff.2 ⟨mOn_apply_mem hV hGy, hb⟩) (fun e => ?_) fun e => ?_)
      · have hz : G y = V v := by rw [← iV (G y), e]
        have h3 := a2
        rw [hz, del_v hV hvS huS hvu hVv, iV] at h3
        exact hVu h3
      · have hz : G y = V u := by rw [← iV (G y), e]
        have h3 := a2
        rw [hz, del_u hV hvS huS hvu hVv, iV] at h3
        exact hVv h3

theorem PM.of_del (hBS : B ⊆ S) (hV : V ∈ mOn S) (hG : G ∈ mOn (S \ B)) (hv : v ∈ S \ B) (hGv : G v = u) (hVv : V v ≠ u)
    (h : PM (del V v u) (swap v u * G) B M) : PM V G B M := by
  obtain ⟨hvS, hvB⟩ := mem_sdiff.1 hv
  have huSB : u ∈ S \ B := hGv ▸ mOn_apply_mem hG hv
  obtain ⟨huS, huB⟩ := mem_sdiff.1 huSB
  have hvu : v ≠ u := by rw [← hGv]; exact (ne_of_mem hG hv).symm
  have hGu : G u = v := by rw [← hGv, inv_of_mem hG]
  have hVu : V u ≠ v := fun e => hVv (by rw [← e, inv_of_mem hV])
  have iV := inv_of_mem hV
  intro p hp
  have p1 : p ≠ v := fun e => hvB (e ▸ hp)
  have p2 : p ≠ u := fun e => huB (e ▸ hp)
  have hval := del_apply hV hvS huS hvu hVv p
  rw [if_neg (not_or.2 ⟨p1, p2⟩)] at hval
  by_cases a1 : p = V v
  · rw [if_pos a1] at hval
    have e : V p = v := by rw [a1, iV]
    right
    refine ⟨by rw [e]; exact hvB, ?_⟩
    rw [e]
    rcases h p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hval] at h1 h2
      rw [h2]
      have := Reach.base (V := V) (G := G) (B := B) (y := v) (by rw [hGv]; exact h1)
      rwa [hGv] at this
    · rw [hval] at h1 h2
      refine Reach.step (by rw [hGv]; exact h1) ?_
      rw [hGv]
      exact h2.of_del hV hG hv hGv hVv (mem_sdiff.2 ⟨mOn_apply_mem hV huS, h1⟩) hVu (ne_of_mem hV huS)
  rw [if_neg a1] at hval
  by_cases a2 : p = V u
  · rw [if_pos a2] at hval
    have e : V p = u := by rw [a2, iV]
    right
    refine ⟨by rw [e]; exact huB, ?_⟩
    rw [e]
    rcases h p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hval] at h1 h2
      rw [h2]
      have := Reach.base (V := V) (G := G) (B := B) (y := u) (by rw [hGu]; exact h1)
      rwa [hGu] at this
    · rw [hval] at h1 h2
      refine Reach.step (by rw [hGu]; exact h1) ?_
      rw [hGu]
      exact h2.of_del hV hG hv hGv hVv (mem_sdiff.2 ⟨mOn_apply_mem hV hvS, h1⟩) (ne_of_mem hV hvS) hVv
  rw [if_neg a2] at hval
  rcases h p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hval] at h1 h2; exact Or.inl ⟨h1, h2⟩
  · rw [hval] at h1 h2
    refine Or.inr ⟨h1, h2.of_del hV hG hv hGv hVv (mem_sdiff.2 ⟨mOn_apply_mem hV (hBS hp), h1⟩) (fun e => ?_) fun e => ?_⟩
    · exact a1 (by rw [← e, iV])
    · exact a2 (by rw [← e, iV])

end del

/-- **Contraction of the edges outside `B`.** -/
theorem contract {α : Type} [Fintype α] [DecidableEq α] {B : Finset α} (hB : B.Nonempty) :
    ∀ (n : ℕ) (S : Finset α) (V G : Perm α), B ⊆ S → (S \ B).card = n → V ∈ mOn S → G ∈ mOn (S \ B) →
      (∀ σ ∈ mOn B, ¬One S V (σ * G)) ∨
        ∃ M ∈ mOn B, (∀ σ ∈ mOn B, One S V (σ * G) ↔ One B M σ) ∧ PM V G B M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S V G hBS hn hV hG
    have hprod : ∀ σ ∈ mOn B, σ * G ∈ mOn S := by
      intro σ hσ
      rw [mem_mOn]
      have hG1 : ∀ x ∈ B, G x = x := fun x hx => eq_of_notMem hG fun h => (mem_sdiff.1 h).2 hx
      have hσ1 : ∀ x ∉ B, σ x = x := fun x hx => eq_of_notMem hσ hx
      have hval : ∀ x, (σ * G) x = if x ∈ B then σ x else G x := by
        intro x
        rw [Perm.mul_apply]
        split_ifs with hx
        · rw [hG1 x hx]
        · refine hσ1 _ fun h => hx ?_
          have := hG1 _ h
          rw [inv_of_mem hG] at this
          rw [this]; exact h
      refine ⟨fun x => ?_, fun x => ?_⟩
      · rw [hval, hval]
        by_cases hx : x ∈ B
        · rw [if_pos hx, if_pos (mOn_apply_mem hσ hx), inv_of_mem hσ]
        · rw [if_neg hx]
          have : G x ∉ B := fun h => hx (by have := hG1 _ h; rw [inv_of_mem hG] at this; rw [this]; exact h)
          rw [if_neg this, inv_of_mem hG]
      · rw [hval]
        by_cases hx : x ∈ B
        · rw [if_pos hx, (mem_mOn.1 hσ).2]; exact ⟨fun h => hBS h, fun _ => hx⟩
        · rw [if_neg hx, (mem_mOn.1 hG).2, mem_sdiff]; exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
    rcases (S \ B).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
    · -- no edge outside
      have hSB : S = B := Subset.antisymm (sdiff_eq_empty_iff_subset.1 h0) hBS
      subst hSB
      rw [h0] at hG
      have hG1 : G = 1 := Equiv.ext fun x => eq_of_notMem hG (notMem_empty x)
      right
      exact ⟨V, hV, fun σ _ => by rw [hG1, mul_one], fun p hp => Or.inl ⟨mOn_apply_mem hV hp, rfl⟩⟩
    · obtain ⟨hvS, hvB⟩ := mem_sdiff.1 hv
      obtain ⟨u, hu⟩ : ∃ u, G v = u := ⟨_, rfl⟩
      have huSB : u ∈ S \ B := hu ▸ mOn_apply_mem hG hv
      obtain ⟨huS, huB⟩ := mem_sdiff.1 huSB
      have hvu : v ≠ u := by rw [← hu]; exact (ne_of_mem hG hv).symm
      have hσu : ∀ σ ∈ mOn B, (σ * G) v = u := fun σ hσ => by
        rw [Perm.mul_apply, hu]; exact eq_of_notMem hσ huB
      by_cases hVv : V v = u
      · left
        intro σ hσ h
        obtain ⟨b, hb⟩ := hB
        have h1 := h {v, u} (by intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          ⟨v, by simp⟩ (by
            intro z hz; rw [mem_insert, mem_singleton] at hz ⊢
            rcases hz with rfl | rfl
            · exact Or.inr hVv
            · exact Or.inl (by rw [← hVv, inv_of_mem hV])) (by
            intro z hz; rw [mem_insert, mem_singleton] at hz ⊢
            rcases hz with rfl | rfl
            · exact Or.inr (hσu σ hσ)
            · exact Or.inl (by rw [← hσu σ hσ, inv_of_mem (hprod σ hσ)]))
        have h2 : b ∈ ({v, u} : Finset α) := h1 ▸ hBS hb
        rw [mem_insert, mem_singleton] at h2
        rcases h2 with rfl | rfl
        exacts [hvB hb, huB hb]
      · have hsub : B ⊆ S \ {v, u} := by
          intro z hz
          rw [mem_sdiff, mem_insert, mem_singleton, not_or]
          exact ⟨hBS hz, fun e => hvB (e ▸ hz), fun e => huB (e ▸ hz)⟩
        have hcard : ((S \ {v, u}) \ B).card < n := by
          rw [← hn]
          refine card_lt_card ⟨sdiff_subset_sdiff sdiff_subset subset_rfl, fun h => ?_⟩
          have := h hv
          rw [mem_sdiff, mem_sdiff] at this
          exact this.1.2 (by simp)
        have hset : (S \ {v, u}) \ B = (S \ B) \ {v, u} := by ext z; simp only [mem_sdiff]; tauto
        have hG' : swap v u * G ∈ mOn ((S \ {v, u}) \ B) := by
          rw [hset]; exact OneFactorizations.Common.swap_mul_mem hG hvu hv hu
        have hcomm : ∀ σ ∈ mOn B, swap v u * (σ * G) = σ * (swap v u * G) := by
          intro σ hσ
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          have h1 : σ v = v := eq_of_notMem hσ hvB
          have h2 : σ u = u := eq_of_notMem hσ huB
          have := Equiv.mul_swap_eq_swap_mul σ v u
          rw [h1, h2] at this
          exact this.symm
        have key : ∀ σ ∈ mOn B, One S V (σ * G) ↔ One (S \ {v, u}) (del V v u) (σ * (swap v u * G)) := by
          intro σ hσ
          rw [one_del hV (hprod σ hσ) hvS (hσu σ hσ) hVv, hcomm σ hσ]
        rcases ih _ hcard (S \ {v, u}) (del V v u) (swap v u * G) hsub rfl (del_mem hV hvS huS hvu hVv) hG' with h | ⟨M, hM, h, hp⟩
        · left; intro σ hσ; rw [key σ hσ]; exact h σ hσ
        · right; exact ⟨M, hM, fun σ hσ => by rw [key σ hσ]; exact h σ hσ, hp.of_del hBS hV hG hv hu hVv⟩

end

end HamiltonDecompositions.Crs
