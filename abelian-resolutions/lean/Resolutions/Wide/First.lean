module

public import Resolutions.Wide.Main

/-!
# The rectangles of the first kind, and what follows from the choice of their columns
-/

@[expose] public section

namespace Resolutions.WideP

open Finset
open scoped Classical
open Groups (Rect Signs Forbidden Carried ZeroMargins Gen Clean uses Lr)

variable {J X A : Type} [Fintype J] [Fintype X] [Fintype A] [DecidableEq J] [DecidableEq X] [DecidableEq A]

/-- The columns `f` of the rectangles of the first kind. -/
structure First (sg : J × X → ℤ) (Φ : Finset (J × X)) (s t : A → J) (π : X → Fin 4) (f : Fin 3 × A × Bool → X) :
    Prop where
  st : ∀ e, s e ≠ t e
  col : ∀ (q : Fin 3 × A) (c : Bool), π (f (q.1, q.2, c)) = if c then 0 else q.1.succ
  apart : ∀ k k' : Fin 3 × A × Bool, k ≠ k' → f k = f k' → s k.2.1 ≠ s k'.2.1 ∧ s k.2.1 ≠ t k'.2.1 ∧
    t k.2.1 ≠ s k'.2.1 ∧ t k.2.1 ≠ t k'.2.1
  frees : ∀ k : Fin 3 × A × Bool, sg (s k.2.1, f k) = 0 ∧ (s k.2.1, f k) ∉ Φ
  freet : ∀ k : Fin 3 × A × Bool, sg (t k.2.1, f k) = 0 ∧ (t k.2.1, f k) ∉ Φ

def R1 (s t : A → J) (f : Fin 3 × A × Bool → X) (q : Fin 3 × A) : Rect J X :=
  ((s q.2, f (q.1, q.2, false)), (t q.2, f (q.1, q.2, true)))

theorem R1_ent (s t : A → J) (f : Fin 3 × A × Bool → X) (q : Fin 3 × A) (i : J) (x : X) :
    (R1 s t f q).ent (i, x) = ((if i = s q.2 then 1 else 0) - if i = t q.2 then 1 else 0) *
      ((if x = f (q.1, q.2, false) then 1 else 0) - if x = f (q.1, q.2, true) then 1 else 0) := rfl

/-- The signs which remain for the rectangles of the second kind. -/
noncomputable def sg1 (sg : J × X → ℤ) (s t : A → J) (f : Fin 3 × A × Bool → X) (p : J × X) : ℤ :=
  sg p - ∑ q, (R1 s t f q).ent p

variable {sg : J × X → ℤ} {Φ : Finset (J × X)} {s t : A → J} {π : X → Fin 4} {f : Fin 3 × A × Bool → X}

namespace First

theorem ok1 (H : First sg Φ s t π f) (q : Fin 3 × A) : (R1 s t f q).Ok := by
  refine ⟨H.st _, fun e => ?_⟩
  have a := H.col q false
  have c := H.col q true
  change f (q.1, q.2, false) = f (q.1, q.2, true) at e
  rw [e, c] at a
  exact (Fin.succ_ne_zero q.1) (by simpa using a.symm)

theorem used (q : Fin 3 × A) (p : J × X) (h : (R1 s t f q).Pos p ∨ (R1 s t f q).Neg p) :
    ∃ c, p.2 = f (q.1, q.2, c) ∧ (p.1 = s q.2 ∨ p.1 = t q.2) := by
  rcases h with (rfl | rfl) | (rfl | rfl)
  · exact ⟨false, rfl, Or.inl rfl⟩
  · exact ⟨true, rfl, Or.inr rfl⟩
  · exact ⟨true, rfl, Or.inl rfl⟩
  · exact ⟨false, rfl, Or.inr rfl⟩

theorem uniq (H : First sg Φ s t π f) (q q' : Fin 3 × A) (p : J × X) (h : (R1 s t f q).Pos p ∨ (R1 s t f q).Neg p)
    (h' : (R1 s t f q').Pos p ∨ (R1 s t f q').Neg p) : q = q' := by
  obtain ⟨c, e, r⟩ := used q p h
  obtain ⟨c', e', r'⟩ := used q' p h'
  by_cases same : (q.1, q.2, c) = (q'.1, q'.2, c')
  · simp only [Prod.mk.injEq] at same
    exact Prod.ext same.1 same.2.1
  have a := H.apart _ _ same (e.symm.trans e')
  rcases r with r | r <;> rcases r' with r' | r'
  · exact absurd (r.symm.trans r') a.1
  · exact absurd (r.symm.trans r') a.2.1
  · exact absurd (r.symm.trans r') a.2.2.1
  · exact absurd (r.symm.trans r') a.2.2.2

theorem free (H : First sg Φ s t π f) (q : Fin 3 × A) (p : J × X)
    (h : (R1 s t f q).Pos p ∨ (R1 s t f q).Neg p) : sg p = 0 ∧ p ∉ Φ := by
  obtain ⟨c, e, r⟩ := used q p h
  have pe : p = (p.1, f (q.1, q.2, c)) := Prod.ext rfl e
  rcases r with r | r
  · rw [pe, r]; exact H.frees (q.1, q.2, c)
  · rw [pe, r]; exact H.freet (q.1, q.2, c)

theorem sumT (H : First sg Φ s t π f) (T : Finset (Fin 3 × A)) (q : Fin 3 × A) (p : J × X)
    (h : (R1 s t f q).Pos p ∨ (R1 s t f q).Neg p) :
    ∑ q' ∈ T, (R1 s t f q').ent p = if q ∈ T then (R1 s t f q).ent p else 0 := by
  rw [← sum_ite_eq' T q fun q' => (R1 s t f q').ent p]
  refine sum_congr rfl fun q' _ => ?_
  split_ifs with e
  · rfl
  refine ent_off (fun c => e ?_) fun c => e ?_
  · exact H.uniq q' q p (Or.inl c) h
  · exact H.uniq q' q p (Or.inr c) h

theorem sum0 (T : Finset (Fin 3 × A)) (p : J × X) (h : ∀ q, ¬((R1 s t f q).Pos p ∨ (R1 s t f q).Neg p)) :
    ∑ q' ∈ T, (R1 s t f q').ent p = 0 :=
  sum_eq_zero fun q _ => ent_off (fun c => h q (Or.inl c)) fun c => h q (Or.inr c)

theorem at_used (H : First sg Φ s t π f) (q : Fin 3 × A) (p : J × X)
    (h : (R1 s t f q).Pos p ∨ (R1 s t f q).Neg p) : sg1 sg s t f p = -(R1 s t f q).ent p := by
  unfold sg1
  rw [H.sumT univ q p h, if_pos (mem_univ _), (H.free q p h).1, zero_sub]

theorem at_free (p : J × X) (h : ∀ q, ¬((R1 s t f q).Pos p ∨ (R1 s t f q).Neg p)) : sg1 sg s t f p = sg p := by
  unfold sg1
  rw [sum0 univ p h, sub_zero]

theorem val (H : First sg Φ s t π f) (hs : ∀ p, sg p = -1 ∨ sg p = 0 ∨ sg p = 1) (p : J × X) :
    sg1 sg s t f p = -1 ∨ sg1 sg s t f p = 0 ∨ sg1 sg s t f p = 1 := by
  by_cases h : ∃ q, (R1 s t f q).Pos p ∨ (R1 s t f q).Neg p
  · obtain ⟨q, h⟩ := h
    rw [H.at_used q p h]
    rcases h with h | h
    · rw [ent_pos (H.ok1 q) h]; exact Or.inl rfl
    · rw [ent_neg (H.ok1 q) h]; exact Or.inr (Or.inr (by norm_num))
  · rw [at_free p fun q c => h ⟨q, c⟩]; exact hs p

theorem one1 (H : First sg Φ s t π f) (p : J × X) (S : Finset (Rect J X))
    (h : ∀ r ∈ S, r ∈ univ.image (R1 s t f) ∧ (r.Pos p ∨ r.Neg p)) : S.card ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  obtain ⟨q, -, rfl⟩ := mem_image.1 (h x hx).1
  obtain ⟨q', -, rfl⟩ := mem_image.1 (h y hy).1
  rw [H.uniq q q' p (h _ hx).2 (h _ hy).2]

end First

/-- The signs and the forbidden places of a sub-table. -/
theorem sub_tables (H : First sg Φ s t π f) (hsval : ∀ p, sg p = -1 ∨ sg p = 0 ∨ sg p = 1) (hout : ∀ p ∈ Φ, sg p = 0)
    (Ur : J → Finset X) (Uc : X → Finset J) (hUr : ∀ i x q, (R1 s t f q).Pos (i, x) ∨ (R1 s t f q).Neg (i, x) → x ∈ Ur i)
    (hUc : ∀ i x q, (R1 s t f q).Pos (i, x) ∨ (R1 s t f q).Neg (i, x) → i ∈ Uc x) {m : ℝ}
    (srow : ∀ i, ((univ.filter fun x => sg (i, x) ≠ 0).card : ℝ) + (Ur i).card ≤ m)
    (scol : ∀ x, ((univ.filter fun i => sg (i, x) ≠ 0).card : ℝ) + (Uc x).card ≤ m)
    (frow : ∀ i, ((univ.filter fun x => (i, x) ∈ Φ).card : ℝ) ≤ m)
    (fcol : ∀ x, ((univ.filter fun i => (i, x) ∈ Φ).card : ℝ) ≤ m) (a : Fin 4) :
    Signs (fun p : J × {x // π x = a} => sg1 sg s t f (p.1, p.2.1)) m ∧
      Forbidden (fun p : J × {x // π x = a} => sg1 sg s t f (p.1, p.2.1))
        (univ.filter fun p => (p.1, p.2.1) ∈ Φ) m := by
  have val_count : ∀ (S : Finset {x // π x = a}) (T : Finset X), (∀ x ∈ S, x.1 ∈ T) → S.card ≤ T.card :=
    fun S T h => card_le_card_of_injOn Subtype.val (fun x hx => h x hx) fun _ _ _ _ e => Subtype.ext e
  have key : ∀ i x, sg1 sg s t f (i, x) ≠ 0 → sg (i, x) ≠ 0 ∨ x ∈ Ur i ∧ i ∈ Uc x := by
    intro i x z
    by_cases u : ∃ q, (R1 s t f q).Pos (i, x) ∨ (R1 s t f q).Neg (i, x)
    · obtain ⟨q, u⟩ := u
      exact Or.inr ⟨hUr i x q u, hUc i x q u⟩
    · rw [First.at_free _ fun q c => u ⟨q, c⟩] at z
      exact Or.inl z
  refine ⟨⟨fun p => H.val hsval _, fun i => ?_, fun x => ?_⟩, ⟨fun p hp => ?_, fun i => ?_, fun x => ?_⟩⟩
  · have h := val_count (univ.filter fun x => sg1 sg s t f (i, x.1) ≠ 0)
      ((univ.filter fun x => sg (i, x) ≠ 0) ∪ Ur i) fun x hx => by
        rw [mem_union, mem_filter]
        exact (key i x.1 (mem_filter.1 hx).2).imp (fun q => ⟨mem_univ _, q⟩) And.left
    have h' := h.trans (card_union_le _ _)
    refine le_trans ?_ (srow i)
    exact_mod_cast h'
  · have c : (univ.filter fun i => sg1 sg s t f (i, x.1) ≠ 0) ⊆ (univ.filter fun i => sg (i, x.1) ≠ 0) ∪ Uc x.1 := by
      intro i hi
      rw [mem_union, mem_filter]
      exact (key i x.1 (mem_filter.1 hi).2).imp (fun q => ⟨mem_univ _, q⟩) And.right
    have h := (card_le_card c).trans (card_union_le _ _)
    refine le_trans ?_ (scol x.1)
    exact_mod_cast h
  · have m' := (mem_filter.1 hp).2
    show sg1 sg s t f _ = 0
    rw [First.at_free _ fun q c => (H.free q _ c).2 m']
    exact hout _ m'
  · have h := val_count (univ.filter fun x => (i, x) ∈ univ.filter fun p : J × {x // π x = a} => (p.1, p.2.1) ∈ Φ)
      (univ.filter fun x => (i, x) ∈ Φ) fun x hx =>
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hx).2).2⟩
    refine le_trans ?_ (frow i)
    exact_mod_cast h
  · have c : (univ.filter fun i => (i, x) ∈ univ.filter fun p : J × {x // π x = a} => (p.1, p.2.1) ∈ Φ) ⊆
        univ.filter fun i => (i, x.1) ∈ Φ := fun i hi =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hi).2).2⟩
    refine le_trans ?_ (fcol x.1)
    exact_mod_cast card_le_card c

/-- The rectangles of the second kind. -/
noncomputable def T2 {π : X → Fin 4} (L : ∀ a : Fin 4, Finset (Rect J {x // π x = a})) : Finset (Rect J X) :=
  univ.biUnion fun a => (L a).image emb

theorem mem2 (L : ∀ a : Fin 4, Finset (Rect J {x // π x = a})) (r : Rect J X) (hr : r ∈ T2 L) (p : J × X) :
    (r.Pos p → ∃ r' ∈ L (π p.2), emb r' = r ∧ r'.Pos (p.1, ⟨p.2, rfl⟩)) ∧
      (r.Neg p → ∃ r' ∈ L (π p.2), emb r' = r ∧ r'.Neg (p.1, ⟨p.2, rfl⟩)) := by
  obtain ⟨a, -, h⟩ := mem_biUnion.1 hr
  obtain ⟨r', r'L, rfl⟩ := mem_image.1 h
  refine ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨e, q⟩ := (emb_pos r' p).1 c
    subst e
    exact ⟨r', r'L, rfl, q⟩
  · obtain ⟨e, q⟩ := (emb_neg r' p).1 c
    subst e
    exact ⟨r', r'L, rfl, q⟩

theorem sign_second {π : X → Fin 4} (g : J × X → ℤ) (Φ : Finset (J × X))
    (L : ∀ a : Fin 4, Finset (Rect J {x // π x = a}))
    (Lsign : ∀ a, ∀ r ∈ L a, ∀ p, (r.Pos p → g (p.1, p.2.1) ≠ -1 ∧ (p.1, p.2.1) ∉ Φ) ∧
      (r.Neg p → g (p.1, p.2.1) ≠ 1 ∧ (p.1, p.2.1) ∉ Φ)) :
    ∀ r ∈ T2 L, ∀ p, (r.Pos p → g p ≠ -1 ∧ p ∉ Φ) ∧ (r.Neg p → g p ≠ 1 ∧ p ∉ Φ) := by
  intro r hr p
  refine ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨r', r'L, -, q⟩ := (mem2 L r hr p).1 c
    exact (Lsign _ r' r'L _).1 q
  · obtain ⟨r', r'L, -, q⟩ := (mem2 L r hr p).2 c
    exact (Lsign _ r' r'L _).2 q

end Resolutions.WideP
