module

public import LatinSeq.Steps

@[expose] public section

/-!
# Switchings in the bipartite configuration model

The half-edges of each side are `Fin n × Fin k`; a configuration is a permutation `σ` (half-edges of the columns to
half-edges of the symbols). `dts σ`: ordered pairs of distinct half-edges at the same column, sent to the same symbol.
`cls n k m`: configurations with `2 m` such pairs. `dbl_step`: a lower bound for `cls (m+1) / cls m`.
-/

namespace LatinSeq.Sparse

open Finset Equiv
open scoped Classical

noncomputable section

variable {n k m : ℕ}

abbrev HE (n k : ℕ) := Fin n × Fin k

/-- Ordered pairs of distinct half-edges at the same vertex. -/
def pr (n k : ℕ) : Finset (HE n k × HE n k) := univ.filter fun z => z.1 ≠ z.2 ∧ z.1.1 = z.2.1

/-- Pairs whose images are distinct and at the same vertex. -/
def qr (σ : Perm (HE n k)) : Finset (HE n k × HE n k) := univ.filter fun z => z.1 ≠ z.2 ∧ (σ z.1).1 = (σ z.2).1

def dts (σ : Perm (HE n k)) : Finset (HE n k × HE n k) :=
  univ.filter fun z => z.1 ≠ z.2 ∧ z.1.1 = z.2.1 ∧ (σ z.1).1 = (σ z.2).1

/-- Half-edges on a multiple edge. -/
def Bd (σ : Perm (HE n k)) : Finset (HE n k) := (dts σ).image Prod.fst

def cls (n k m : ℕ) : Finset (Perm (HE n k)) := univ.filter fun σ => (dts σ).card = 2 * m

lemma mem_Bd {σ : Perm (HE n k)} {p : HE n k} : p ∈ Bd σ ↔ ∃ q, p ≠ q ∧ p.1 = q.1 ∧ (σ p).1 = (σ q).1 := by
  unfold Bd dts
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, h1, rfl⟩ := mem_image.1 h
    exact ⟨b, (mem_filter.1 h1).2⟩
  · rintro ⟨q, h⟩
    exact mem_image.2 ⟨(p, q), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

lemma card_Bd {σ : Perm (HE n k)} (h : σ ∈ cls n k m) : (Bd σ).card ≤ 2 * m :=
  card_image_le.trans (mem_filter.1 h).2.le

/-! ## The switching -/

/-- The conditions on `(a₁, a₂), (y₁, y₂)`. -/
def Good (σ : Perm (HE n k)) (a y : HE n k × HE n k) : Prop :=
  a ∈ pr n k ∧ y ∈ qr σ ∧ a.1 ∉ Bd σ ∧ a.2 ∉ Bd σ ∧ y.1 ∉ Bd σ ∧ y.2 ∉ Bd σ ∧
    (∀ g : HE n k, g.1 = a.1.1 → (σ g).1 ≠ (σ y.1).1) ∧
    (∀ g : HE n k, g.1 = y.1.1 → (σ g).1 ≠ (σ a.1).1) ∧
    ∀ g : HE n k, g.1 = y.2.1 → (σ g).1 ≠ (σ a.2).1

/-- The new configuration. -/
def sw (σ : Perm (HE n k)) (a y : HE n k × HE n k) : Perm (HE n k) := σ * swap a.1 y.1 * swap a.2 y.2

lemma sw_inv (σ : Perm (HE n k)) (a y : HE n k × HE n k) : sw σ a y * swap a.2 y.2 * swap a.1 y.1 = σ := by
  unfold sw
  rw [mul_assoc (σ * _), swap_mul_self, mul_one, mul_assoc, swap_mul_self, mul_one]

lemma dts_sw {σ : Perm (HE n k)} {a y : HE n k × HE n k} (h : Good σ a y) :
    dts (sw σ a y) = insert a (insert a.swap (dts σ)) ∧ a ∉ insert a.swap (dts σ) ∧ a.swap ∉ dts σ := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨y1, y2⟩ := y
  obtain ⟨ha, hy, b1, b2, b3, b4, n0, n1, n2⟩ := h
  obtain ⟨-, a12, au⟩ := mem_filter.1 ha
  obtain ⟨-, y12, yv⟩ := mem_filter.1 hy
  dsimp only at *
  simp only [mem_Bd, not_exists, not_and] at b1 b2 b3 b4
  have d11 : y1 ≠ a1 := fun e => n0 y1 (by rw [e]) rfl
  have d12 : y1 ≠ a2 := fun e => n0 y1 (by rw [e, au]) rfl
  have d21 : y2 ≠ a1 := fun e => n0 y2 (by rw [e]) yv.symm
  have d22 : y2 ≠ a2 := fun e => n0 y2 (by rw [e, au]) yv.symm
  set τ := sw σ (a1, a2) (y1, y2) with hτ
  have t1 : τ a1 = σ y1 := by
    rw [hτ]; unfold sw
    rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne a12 d21.symm, swap_apply_left]
  have t2 : τ a2 = σ y2 := by
    rw [hτ]; unfold sw
    rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne d21 y12.symm]
  have t3 : τ y1 = σ a1 := by
    rw [hτ]; unfold sw
    rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne d12 y12, swap_apply_right]
  have t4 : τ y2 = σ a2 := by
    rw [hτ]; unfold sw
    rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne a12.symm d12.symm]
  have t5 : ∀ h, h ≠ a1 → h ≠ a2 → h ≠ y1 → h ≠ y2 → τ h = σ h := by
    intro h h1 h2 h3 h4
    rw [hτ]; unfold sw
    rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne h2 h4, swap_apply_of_ne_of_ne h1 h3]
  have key : ∀ p q : HE n k, p ≠ q → p.1 = q.1 →
      ((τ p).1 = (τ q).1 ↔ (p = a1 ∧ q = a2) ∨ (p = a2 ∧ q = a1) ∨ (σ p).1 = (σ q).1) := by
    -- one half of the cases, by symmetry
    have half : ∀ p q : HE n k, p ≠ q → p.1 = q.1 → (p = a1 ∨ p = a2 ∨ p = y1 ∨ p = y2) →
        ((τ p).1 = (τ q).1 ↔ (p = a1 ∧ q = a2) ∨ (p = a2 ∧ q = a1) ∨ (σ p).1 = (σ q).1) := by
      intro p q hpq hv hp
      by_cases q1 : q = a1
      · subst q1
        rcases hp with rfl | rfl | rfl | rfl
        · exact absurd rfl hpq
        · rw [t1, t2]; exact iff_of_true yv.symm (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rw [t1, t3]
          refine iff_of_false (fun e => n0 _ rfl e) ?_
          rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
          exacts [d11 h, d12 h, b3 _ hpq hv h]
        · rw [t1, t4]
          refine iff_of_false (fun e => n0 _ au.symm e) ?_
          rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
          exacts [d21 h, d22 h, b4 _ hpq hv h]
      by_cases q2 : q = a2
      · subst q2
        rcases hp with rfl | rfl | rfl | rfl
        · rw [t1, t2]; exact iff_of_true yv (Or.inl ⟨rfl, rfl⟩)
        · exact absurd rfl hpq
        · rw [t2, t3]
          refine iff_of_false (fun e => n0 _ rfl (e.trans yv.symm)) ?_
          rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
          exacts [d11 h, d12 h, b3 _ hpq hv h]
        · rw [t2, t4]
          refine iff_of_false (fun e => n0 _ au.symm (e.trans yv.symm)) ?_
          rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
          exacts [d21 h, d22 h, b4 _ hpq hv h]
      have rhs : ¬ ((p = a1 ∧ q = a2) ∨ (p = a2 ∧ q = a1) ∨ (σ p).1 = (σ q).1) := by
        rintro (⟨-, h⟩ | ⟨-, h⟩ | h)
        · exact q2 h
        · exact q1 h
        · rcases hp with rfl | rfl | rfl | rfl
          exacts [b1 _ hpq hv h, b2 _ hpq hv h, b3 _ hpq hv h, b4 _ hpq hv h]
      refine iff_of_false (fun e => ?_) rhs
      by_cases q3 : q = y1
      · subst q3
        rcases hp with rfl | rfl | rfl | rfl
        · rw [t1, t3] at e; exact n0 _ rfl e.symm
        · rw [t2, t3] at e; exact n0 _ rfl (e.symm.trans yv.symm)
        · exact hpq rfl
        · rw [t4, t3] at e; exact b1 _ a12 au e.symm
      by_cases q4 : q = y2
      · subst q4
        rcases hp with rfl | rfl | rfl | rfl
        · rw [t1, t4] at e; exact n0 _ au.symm e.symm
        · rw [t2, t4] at e; exact n0 _ au.symm (e.symm.trans yv.symm)
        · rw [t3, t4] at e; exact b1 _ a12 au e
        · exact hpq rfl
      rw [t5 q q1 q2 q3 q4] at e
      rcases hp with rfl | rfl | rfl | rfl
      · rw [t1] at e; exact n0 q hv.symm e.symm
      · rw [t2] at e; exact n0 q (hv.symm.trans au.symm) (e.symm.trans yv.symm)
      · rw [t3] at e; exact n1 q hv.symm e.symm
      · rw [t4] at e; exact n2 q hv.symm e.symm
    intro p q hpq hv
    by_cases hp : p = a1 ∨ p = a2 ∨ p = y1 ∨ p = y2
    · exact half p q hpq hv hp
    by_cases hq : q = a1 ∨ q = a2 ∨ q = y1 ∨ q = y2
    · have h := half q p hpq.symm hv.symm hq
      rw [eq_comm, h]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | h)
        exacts [Or.inr (Or.inl ⟨h2, h1⟩), Or.inl ⟨h2, h1⟩, Or.inr (Or.inr h.symm)]
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | h)
        exacts [Or.inr (Or.inl ⟨h2, h1⟩), Or.inl ⟨h2, h1⟩, Or.inr (Or.inr h.symm)]
    simp only [not_or] at hp hq
    rw [t5 p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2, t5 q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2]
    refine ⟨fun h => Or.inr (Or.inr h), ?_⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
    exacts [absurd h hp.1, absurd h hp.2.1, h]
  have n3 : (a2, a1) ∉ dts σ := by
    intro h
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 h
    exact b2 _ h1 h2 h3
  have n4 : (a1, a2) ∉ dts σ := by
    intro h
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 h
    exact b1 _ h1 h2 h3
  refine ⟨?_, ?_, n3⟩
  · ext ⟨p, q⟩
    simp only [mem_insert, Prod.mk.injEq, Prod.swap, Prod.fst, Prod.snd]
    unfold dts
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases (key p q h1 h2).1 h3 with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨h1, h2, h⟩)]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨a12, au, (key _ _ a12 au).2 (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨a12.symm, au.symm, (key _ _ a12.symm au.symm).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨h1, h2, (key p q h1 h2).2 (Or.inr (Or.inr h3))⟩
  · rw [mem_insert, not_or]
    refine ⟨fun e => a12 (congrArg Prod.fst e), n4⟩

lemma sw_mem {σ : Perm (HE n k)} (hσ : σ ∈ cls n k m) {a y : HE n k × HE n k} (h : Good σ a y) :
    sw σ a y ∈ cls n k (m + 1) ∧ a ∈ dts (sw σ a y) := by
  obtain ⟨h1, h2, h3⟩ := dts_sw h
  refine ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, by rw [h1]; exact mem_insert_self _ _⟩
  rw [h1, card_insert_of_notMem h2, card_insert_of_notMem h3, (mem_filter.1 hσ).2]
  ring

/-! ## Counting the pairs -/

lemma card_pr_fst (S : Finset (HE n k)) : ((pr n k).filter fun z => z.1 ∈ S).card = S.card * (k - 1) := by
  have mt : ∀ z ∈ (pr n k).filter fun z => z.1 ∈ S, z.1 ∈ S := fun z hz => (mem_filter.1 hz).2
  rw [card_eq_sum_card_fiberwise mt, sum_const_nat]
  intro a ha
  have e : ((pr n k).filter fun z => z.1 ∈ S).filter (fun z => z.1 = a) =
      ((univ : Finset (Fin k)).erase a.2).image fun j => (a, ((a.1, j) : HE n k)) := by
    ext ⟨p, q⟩
    simp only [pr, mem_filter, mem_univ, true_and, mem_image, mem_erase, and_true]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, -⟩, rfl⟩
      exact ⟨q.2, fun e => h1 (Prod.ext h2 e.symm), Prod.ext rfl (Prod.ext h2 rfl)⟩
    · rintro ⟨j, hj, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨⟨⟨fun e => hj (congrArg Prod.snd e).symm, rfl⟩, ha⟩, rfl⟩
  rw [e, card_image_of_injective, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  intro i j h
  exact congrArg (fun z : HE n k × HE n k => z.2.2) h

lemma card_pr_snd (S : Finset (HE n k)) : ((pr n k).filter fun z => z.2 ∈ S).card = S.card * (k - 1) := by
  rw [← card_pr_fst]
  refine card_equiv (Equiv.prodComm _ _) fun z => ?_
  simp only [pr, mem_filter, mem_univ, true_and, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [ne_comm, eq_comm (a := z.1.1)]

lemma card_qr_fst (σ : Perm (HE n k)) (S : Finset (HE n k)) :
    ((qr σ).filter fun z => z.1 ∈ S).card = S.card * (k - 1) := by
  rw [← card_map σ.toEmbedding, ← card_pr_fst]
  refine card_equiv (Equiv.prodCongr σ σ) fun z => ?_
  simp only [pr, qr, mem_filter, mem_univ, true_and, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    mem_map_equiv, Equiv.symm_apply_apply, ne_eq, σ.injective.eq_iff]

lemma card_qr_snd (σ : Perm (HE n k)) (S : Finset (HE n k)) :
    ((qr σ).filter fun z => z.2 ∈ S).card = S.card * (k - 1) := by
  rw [← card_map σ.toEmbedding, ← card_pr_snd]
  refine card_equiv (Equiv.prodCongr σ σ) fun z => ?_
  simp only [pr, qr, mem_filter, mem_univ, true_and, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    mem_map_equiv, Equiv.symm_apply_apply, ne_eq, σ.injective.eq_iff]

lemma card_pr : (pr n k).card = n * k * (k - 1) := by
  have h := card_pr_fst (n := n) (k := k) univ
  simpa using h

lemma card_qr (σ : Perm (HE n k)) : (qr σ).card = n * k * (k - 1) := by
  have h := card_qr_fst σ univ
  simpa using h

lemma card_vertex (u : Fin n) : (univ.filter fun h : HE n k => h.1 = u).card = k := by
  have e : (univ.filter fun h : HE n k => h.1 = u) = univ.image fun j : Fin k => ((u, j) : HE n k) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [e, card_image_of_injective _ fun i j h => congrArg Prod.snd h, card_univ, Fintype.card_fin]

lemma card_vertex' (σ : Perm (HE n k)) (v : Fin n) : (univ.filter fun h : HE n k => (σ h).1 = v).card = k := by
  refine Eq.trans ?_ (card_vertex (k := k) v)
  exact card_equiv σ fun h => by simp

/-- Half-edges sent to a neighbour of the vertex `u`. -/
lemma card_nb (σ : Perm (HE n k)) (u : Fin n) :
    (univ.filter fun h : HE n k => ∃ g : HE n k, g.1 = u ∧ (σ g).1 = (σ h).1).card ≤ k * k := by
  have e : (univ.filter fun h : HE n k => ∃ g : HE n k, g.1 = u ∧ (σ g).1 = (σ h).1) ⊆
      (univ.filter fun g : HE n k => g.1 = u).biUnion fun g => univ.filter fun h : HE n k => (σ h).1 = (σ g).1 := by
    intro h hh
    obtain ⟨g, h1, h2⟩ := (mem_filter.1 hh).2
    exact mem_biUnion.2 ⟨g, mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2.symm⟩⟩
  refine (card_le_card e).trans ((card_biUnion_le_card_mul _ _ k fun g _ => (card_vertex' σ _).le).trans ?_)
  rw [card_vertex]

/-- Half-edges at a neighbour of the symbol `v`. -/
lemma card_nb' (σ : Perm (HE n k)) (v : Fin n) :
    (univ.filter fun h : HE n k => ∃ g : HE n k, g.1 = h.1 ∧ (σ g).1 = v).card ≤ k * k := by
  have e : (univ.filter fun h : HE n k => ∃ g : HE n k, g.1 = h.1 ∧ (σ g).1 = v) ⊆
      (univ.filter fun g : HE n k => (σ g).1 = v).biUnion fun g => univ.filter fun h : HE n k => h.1 = g.1 := by
    intro h hh
    obtain ⟨g, h1, h2⟩ := (mem_filter.1 hh).2
    exact mem_biUnion.2 ⟨g, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨mem_univ _, h1.symm⟩⟩
  refine (card_le_card e).trans ((card_biUnion_le_card_mul _ _ k fun g _ => (card_vertex _).le).trans ?_)
  rw [card_vertex']

/-- Most pairs of pairs are good. -/
lemma card_good (σ : Perm (HE n k)) (hσ : σ ∈ cls n k m) :
    (n * k * (k - 1)) ^ 2 ≤ (univ.filter fun z : (HE n k × HE n k) × (HE n k × HE n k) => Good σ z.1 z.2).card +
      n * k * (k - 1) * (k - 1) * (8 * m + 3 * k ^ 2) := by
  set P := pr n k with hP
  set Q := qr σ with hQ
  set G := univ.filter fun z : (HE n k × HE n k) × (HE n k × HE n k) => Good σ z.1 z.2 with hG
  set X := Bd σ with hX
  set B1 := (P.filter fun a => a.1 ∈ X) ×ˢ Q with hB1
  set B2 := (P.filter fun a => a.2 ∈ X) ×ˢ Q with hB2
  set B3 := P ×ˢ (Q.filter fun y => y.1 ∈ X) with hB3
  set B4 := P ×ˢ (Q.filter fun y => y.2 ∈ X) with hB4
  set B5 := P.biUnion fun a => ({a} : Finset (HE n k × HE n k)) ×ˢ (Q.filter fun y => y.1 ∈
    univ.filter fun h : HE n k => ∃ g : HE n k, g.1 = a.1.1 ∧ (σ g).1 = (σ h).1) with hB5
  set B6 := P.biUnion fun a => ({a} : Finset (HE n k × HE n k)) ×ˢ (Q.filter fun y => y.1 ∈
    univ.filter fun h : HE n k => ∃ g : HE n k, g.1 = h.1 ∧ (σ g).1 = (σ a.1).1) with hB6
  set B7 := P.biUnion fun a => ({a} : Finset (HE n k × HE n k)) ×ˢ (Q.filter fun y => y.2 ∈
    univ.filter fun h : HE n k => ∃ g : HE n k, g.1 = h.1 ∧ (σ g).1 = (σ a.2).1) with hB7
  have cov : P ×ˢ Q ⊆ G ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 := by
    rintro ⟨a, y⟩ h
    obtain ⟨ha, hy⟩ := mem_product.1 h
    dsimp only at ha hy
    by_contra c
    simp only [mem_union, not_or] at c
    obtain ⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := c
    refine c0 (mem_filter.2 ⟨mem_univ _, ha, hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · exact fun h => c1 (mem_product.2 ⟨mem_filter.2 ⟨ha, h⟩, hy⟩)
    · exact fun h => c2 (mem_product.2 ⟨mem_filter.2 ⟨ha, h⟩, hy⟩)
    · exact fun h => c3 (mem_product.2 ⟨ha, mem_filter.2 ⟨hy, h⟩⟩)
    · exact fun h => c4 (mem_product.2 ⟨ha, mem_filter.2 ⟨hy, h⟩⟩)
    · exact fun g h1 h2 => c5 (mem_biUnion.2 ⟨a, ha, mem_product.2 ⟨mem_singleton_self _,
        mem_filter.2 ⟨hy, mem_filter.2 ⟨mem_univ _, g, h1, h2⟩⟩⟩⟩)
    · exact fun g h1 h2 => c6 (mem_biUnion.2 ⟨a, ha, mem_product.2 ⟨mem_singleton_self _,
        mem_filter.2 ⟨hy, mem_filter.2 ⟨mem_univ _, g, h1, h2⟩⟩⟩⟩)
    · exact fun g h1 h2 => c7 (mem_biUnion.2 ⟨a, ha, mem_product.2 ⟨mem_singleton_self _,
        mem_filter.2 ⟨hy, mem_filter.2 ⟨mem_univ _, g, h1, h2⟩⟩⟩⟩)
  have cP : P.card = n * k * (k - 1) := card_pr
  have cQ : Q.card = n * k * (k - 1) := card_qr σ
  have cX : X.card ≤ 2 * m := card_Bd hσ
  set M := n * k * (k - 1) with hM
  have c1 : B1.card ≤ M * (k - 1) * (2 * m) := by
    rw [hB1, card_product, card_pr_fst, cQ]
    calc X.card * (k - 1) * M ≤ 2 * m * (k - 1) * M := by gcongr
      _ = _ := by ring
  have c2 : B2.card ≤ M * (k - 1) * (2 * m) := by
    rw [hB2, card_product, card_pr_snd, cQ]
    calc X.card * (k - 1) * M ≤ 2 * m * (k - 1) * M := by gcongr
      _ = _ := by ring
  have c3 : B3.card ≤ M * (k - 1) * (2 * m) := by
    rw [hB3, card_product, card_qr_fst, cP]
    calc M * (X.card * (k - 1)) ≤ M * (2 * m * (k - 1)) := by gcongr
      _ = _ := by ring
  have c4 : B4.card ≤ M * (k - 1) * (2 * m) := by
    rw [hB4, card_product, card_qr_snd, cP]
    calc M * (X.card * (k - 1)) ≤ M * (2 * m * (k - 1)) := by gcongr
      _ = _ := by ring
  have c5 : B5.card ≤ M * (k - 1) * k ^ 2 := by
    refine (card_biUnion_le_card_mul _ _ (k * k * (k - 1)) fun a _ => ?_).trans (by rw [cP]; apply le_of_eq; ring)
    rw [card_product, card_singleton, one_mul, card_qr_fst]
    exact Nat.mul_le_mul_right _ (card_nb σ _)
  have c6 : B6.card ≤ M * (k - 1) * k ^ 2 := by
    refine (card_biUnion_le_card_mul _ _ (k * k * (k - 1)) fun a _ => ?_).trans (by rw [cP]; apply le_of_eq; ring)
    rw [card_product, card_singleton, one_mul, card_qr_fst]
    exact Nat.mul_le_mul_right _ (card_nb' σ _)
  have c7 : B7.card ≤ M * (k - 1) * k ^ 2 := by
    refine (card_biUnion_le_card_mul _ _ (k * k * (k - 1)) fun a _ => ?_).trans (by rw [cP]; apply le_of_eq; ring)
    rw [card_product, card_singleton, one_mul, card_qr_snd]
    exact Nat.mul_le_mul_right _ (card_nb' σ _)
  have h := card_le_card cov
  rw [card_product, cP, cQ, ← pow_two] at h
  have u1 := card_union_le (G ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) B7
  have u2 := card_union_le (G ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6
  have u3 := card_union_le (G ∪ B1 ∪ B2 ∪ B3 ∪ B4) B5
  have u4 := card_union_le (G ∪ B1 ∪ B2 ∪ B3) B4
  have u5 := card_union_le (G ∪ B1 ∪ B2) B3
  have u6 := card_union_le (G ∪ B1) B2
  have u7 := card_union_le G B1
  have e : M * (k - 1) * (8 * m + 3 * k ^ 2) = 4 * (M * (k - 1) * (2 * m)) + 3 * (M * (k - 1) * k ^ 2) := by ring
  rw [e]
  linarith

/-- **The switching inequality.** -/
theorem dbl_step : (cls n k m).card * (n * k * (k - 1)) ^ 2 ≤
    (cls n k (m + 1)).card * (2 * (m + 1)) * (n * k) ^ 2 +
      (cls n k m).card * (n * k * (k - 1) * (k - 1) * (8 * m + 3 * k ^ 2)) := by
  set S := (cls n k m).sigma fun σ =>
    univ.filter fun z : (HE n k × HE n k) × (HE n k × HE n k) => Good σ z.1 z.2 with hS
  set T := ((cls n k (m + 1)).sigma fun τ => dts τ ×ˢ (univ : Finset (HE n k × HE n k))) with hT
  have ST : S.card ≤ T.card := by
    refine card_le_card_of_injOn (fun p => ⟨sw p.1 p.2.1 p.2.2, p.2⟩) ?_ ?_
    · rintro ⟨σ, a, y⟩ h
      obtain ⟨h1, h2⟩ := mem_sigma.1 h
      obtain ⟨h3, h4⟩ := sw_mem h1 (mem_filter.1 h2).2
      exact mem_sigma.2 ⟨h3, mem_product.2 ⟨h4, mem_univ _⟩⟩
    · rintro ⟨σ, a, y⟩ - ⟨σ', a', y'⟩ - h
      have h2 : ((a, y) : (HE n k × HE n k) × (HE n k × HE n k)) = (a', y') := congrArg Sigma.snd h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      have h1 : sw σ a y = sw σ' a y := congrArg Sigma.fst h
      have : σ = σ' := by rw [← sw_inv σ a y, h1, sw_inv]
      rw [this]
  have cT : T.card = (cls n k (m + 1)).card * (2 * (m + 1)) * (n * k) ^ 2 := by
    rw [hT, card_sigma, sum_const_nat (m := 2 * (m + 1) * (n * k) ^ 2)]
    · ring
    · intro τ hτ
      rw [card_product, (mem_filter.1 hτ).2, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      ring
  have cS : (cls n k m).card * (n * k * (k - 1)) ^ 2 ≤
      S.card + (cls n k m).card * (n * k * (k - 1) * (k - 1) * (8 * m + 3 * k ^ 2)) := by
    rw [hS, card_sigma, ← smul_eq_mul, ← smul_eq_mul (cls n k m).card, ← sum_const, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun σ hσ => card_good σ hσ
  rw [← cT]
  omega

end

end LatinSeq.Sparse
