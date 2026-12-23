module

public import RuskeySavage.Statements.CircuitsAndSquares

@[expose] public section

/-!
# The demands between the squares

There are `a` squares of the first list, `z` squares of the second list and `N ≥ a + z` main squares, all with
disjoint pieces. The main square `i` is assigned to the square `i` of the first list for `i < a`, and the main
square `N - z + j` to the square `j` of the second list.

`exists_demands` chooses the demands: a target of each square of the first list goes to a source of its main
square, a target of a main square goes to a source of its square of the second list, and consecutive main
squares are chained. An abstract admissibility relation `Adm` stands for the two-target lemma. All the ends of the
demands
are distinct, and the demands connect all the squares.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined

variable {ι : Type} [DecidableEq ι]

/-- The two sources of a square. -/
def src (q : SkelSquare ι) (b : Bool) : ι := if b then q.s₂ else q.s₁

/-- The two targets of a square. -/
def tgt (q : SkelSquare ι) (b : Bool) : ι := if b then q.t₂ else q.t₁

lemma src_mem (q : SkelSquare ι) (b : Bool) : src q b ∈ q.pieces := by
  cases b <;> simp [src, SkelSquare.pieces]

lemma tgt_mem (q : SkelSquare ι) (b : Bool) : tgt q b ∈ q.pieces := by
  cases b <;> simp [tgt, SkelSquare.pieces]

lemma mem_pieces {q : SkelSquare ι} {x : ι} (h : x ∈ q.pieces) :
    (∃ b, x = src q b) ∨ ∃ b, x = tgt q b := by
  simp only [SkelSquare.pieces, mem_insert, mem_singleton] at h
  rcases h with h | h | h | h
  · exact Or.inl ⟨false, h⟩
  · exact Or.inr ⟨false, h⟩
  · exact Or.inl ⟨true, h⟩
  · exact Or.inr ⟨true, h⟩

/-- Four distinct pieces. -/
lemma four_ne {q : SkelSquare ι} (h : q.pieces.card = 4) :
    (∀ b b', src q b = src q b' → b = b') ∧ (∀ b b', tgt q b = tgt q b' → b = b') ∧
      ∀ b b', src q b ≠ tgt q b' := by
  have key : q.s₁ ≠ q.t₁ ∧ q.s₁ ≠ q.s₂ ∧ q.s₁ ≠ q.t₂ ∧ q.t₁ ≠ q.s₂ ∧ q.t₁ ≠ q.t₂ ∧ q.s₂ ≠ q.t₂ := by
    unfold SkelSquare.pieces at h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> rw [he] at h
    · rw [insert_eq_of_mem (by simp)] at h
      have := card_le_three (a := q.t₁) (b := q.s₂) (c := q.t₂); omega
    · rw [insert_eq_of_mem (by simp)] at h
      have := card_le_three (a := q.t₁) (b := q.s₂) (c := q.t₂); omega
    · rw [insert_eq_of_mem (by simp)] at h
      have := card_le_three (a := q.t₁) (b := q.s₂) (c := q.t₂); omega
    · rw [insert_eq_of_mem (a := q.s₂) (by simp)] at h
      have := card_le_three (a := q.s₁) (b := q.s₂) (c := q.t₂); omega
    · rw [insert_eq_of_mem (a := q.t₂) (by simp)] at h
      have := card_le_three (a := q.s₁) (b := q.s₂) (c := q.t₂); omega
    · rw [insert_eq_of_mem (a := q.t₂) (by simp)] at h
      have := card_le_three (a := q.s₁) (b := q.t₁) (c := q.t₂); omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key
  refine ⟨?_, ?_, ?_⟩ <;> intro b b' <;> cases b <;> cases b' <;> simp_all [src, tgt, Ne.symm]

section Demands

variable {a z N : ℕ} (qA : Fin a → SkelSquare ι) (qZ : Fin z → SkelSquare ι)
  (qM : Fin N → SkelSquare ι)

/-- All the squares. -/
def allSq : Fin a ⊕ Fin z ⊕ Fin N → SkelSquare ι := Sum.elim qA (Sum.elim qZ qM)

/-- Output of the choice of the demands, read on labels: `stL i` is a target, `glL i` a source. -/
structure DemandsOK (Adm : ι → ι → Prop) {Δ : Type} (stL glL : Δ → (Fin a ⊕ Fin z ⊕ Fin N) × Bool) :
    Prop where
  st_inj : Function.Injective stL
  gl_inj : Function.Injective glL
  adm : ∀ i, Adm (tgt (allSq qA qZ qM (stL i).1) (stL i).2) (src (allSq qA qZ qM (glL i).1) (glL i).2)
  /-- a square of the first list only sends a demand, from its second target -/
  firstA : ∀ i j, ((stL i).1 = Sum.inl j → (stL i).2 = true) ∧ (glL i).1 ≠ Sum.inl j
  /-- a square of the second list only receives a demand, at its second source -/
  secondZ : ∀ i j, ((glL i).1 = Sum.inr (Sum.inl j) → (glL i).2 = true) ∧ (stL i).1 ≠ Sum.inr (Sum.inl j)
  /-- the demands connect all the squares -/
  conn : ∀ j j', Relation.EqvGen (fun u v => ∃ i, (stL i).1 = u ∧ (glL i).1 = v) j j'

/-- **Choice of the demands.** -/
theorem exists_demands (hN : 0 < N) (haz : a + z ≤ N) {Adm : ι → ι → Prop}
    (h₁ : ∀ x i, ∃ b, Adm x (src (qM i) b)) (h₂ : ∀ y i, ∃ b, Adm (tgt (qM i) b) y) :
    ∃ stL glL : (Fin a ⊕ Fin z ⊕ Fin (N - 1)) → (Fin a ⊕ Fin z ⊕ Fin N) × Bool,
      DemandsOK qA qZ qM Adm stL glL := by
  classical
  -- the main squares assigned to the two lists
  let mA : Fin a → Fin N := fun i => ⟨i.1, by omega⟩
  let mZ : Fin z → Fin N := fun j => ⟨N - z + j.1, by omega⟩
  let m0 : Fin (N - 1) → Fin N := fun i => ⟨i.1, by omega⟩
  let m1 : Fin (N - 1) → Fin N := fun i => ⟨i.1 + 1, by omega⟩
  choose σ hσ using fun i : Fin a => h₁ (tgt (qA i) true) (mA i)
  choose τ hτ using fun j : Fin z => h₂ (src (qZ j) true) (mZ j)
  -- the two ends of the link from `m0 i` to `m1 i`
  have hch : ∀ i : Fin (N - 1), ∃ b b' : Bool, Adm (tgt (qM (m0 i)) b) (src (qM (m1 i)) b') ∧
      (∀ j, m0 i = mZ j → b ≠ τ j) ∧ ∀ j, m1 i = mA j → b' ≠ σ j := by
    intro i
    by_cases h : ∃ j, m1 i = mA j
    · -- the source is forced, the target is free
      obtain ⟨j, hj⟩ := h
      obtain ⟨b, hb⟩ := h₂ (src (qM (m1 i)) (!σ j)) (m0 i)
      refine ⟨b, !σ j, hb, fun j' hj' => ?_, fun j' hj' => ?_⟩
      · exfalso
        have h1 := congrArg Fin.val hj
        have h2 := congrArg Fin.val hj'
        simp only [m0, m1, mA, mZ] at h1 h2
        have := j.2; omega
      · have : j' = j := by
          apply Fin.ext
          have h1 := congrArg Fin.val hj
          have h2 := congrArg Fin.val hj'
          simp only [m1, mA] at h1 h2
          omega
        rw [this]; cases σ j <;> simp
    · -- the source is free
      by_cases h' : ∃ j, m0 i = mZ j
      · obtain ⟨j, hj⟩ := h'
        obtain ⟨b', hb'⟩ := h₁ (tgt (qM (m0 i)) (!τ j)) (m1 i)
        refine ⟨!τ j, b', hb', fun j' hj' => ?_, fun j' hj' => absurd ⟨j', hj'⟩ h⟩
        have : j' = j := by
          apply Fin.ext
          have h1 := congrArg Fin.val hj
          have h2 := congrArg Fin.val hj'
          simp only [m0, mZ] at h1 h2
          omega
        rw [this]; cases τ j <;> simp
      · obtain ⟨b', hb'⟩ := h₁ (tgt (qM (m0 i)) true) (m1 i)
        exact ⟨true, b', hb', fun j' hj' => absurd ⟨j', hj'⟩ h', fun j' hj' => absurd ⟨j', hj'⟩ h⟩
  choose τ' σ' hadm hτ' hσ' using hch
  let stL : (Fin a ⊕ Fin z ⊕ Fin (N - 1)) → (Fin a ⊕ Fin z ⊕ Fin N) × Bool :=
    Sum.elim (fun i => (Sum.inl i, true)) (Sum.elim (fun j => (Sum.inr (Sum.inr (mZ j)), τ j))
      fun i => (Sum.inr (Sum.inr (m0 i)), τ' i))
  let glL : (Fin a ⊕ Fin z ⊕ Fin (N - 1)) → (Fin a ⊕ Fin z ⊕ Fin N) × Bool :=
    Sum.elim (fun i => (Sum.inr (Sum.inr (mA i)), σ i)) (Sum.elim (fun j => (Sum.inr (Sum.inl j), true))
      fun i => (Sum.inr (Sum.inr (m1 i)), σ' i))
  have iA : Function.Injective mA := fun i j h => Fin.ext (by
    have := congrArg Fin.val h; exact this)
  have iZ : Function.Injective mZ := fun i j h => Fin.ext (by
    have := congrArg Fin.val h; simp only [mZ] at this; omega)
  have i0 : Function.Injective m0 := fun i j h => Fin.ext (by
    have := congrArg Fin.val h; exact this)
  have i1 : Function.Injective m1 := fun i j h => Fin.ext (by
    have := congrArg Fin.val h; simp only [m1] at this; omega)
  refine ⟨stL, glL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | j | i) (i' | j' | i') h <;>
      simp only [stL, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_and, and_true] at h
    · rw [h]
    · rw [iZ h.1]
    · exact absurd h.2.symm (hτ' i' j h.1.symm)
    · exact absurd h.2 (hτ' i j' h.1)
    · rw [i0 h.1]
  · rintro (i | j | i) (i' | j' | i') h <;>
      simp only [glL, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_and, and_true] at h
    · rw [iA h.1]
    · exact absurd h.2.symm (hσ' i' i h.1.symm)
    · rw [h]
    · exact absurd h.2 (hσ' i i' h.1)
    · rw [i1 h.1]
  · rintro (i | j | i)
    · exact hσ i
    · exact hτ j
    · exact hadm i
  · rintro (i | j | i) j' <;> simp [stL, glL]
  · rintro (i | j | i) j' <;> simp [stL, glL]
  · -- everything is connected to the first main square
    let r : (Fin a ⊕ Fin z ⊕ Fin N) → (Fin a ⊕ Fin z ⊕ Fin N) → Prop :=
      fun u v => ∃ i, (stL i).1 = u ∧ (glL i).1 = v
    have hM : ∀ (m : ℕ) (hm : m < N), Relation.EqvGen r (Sum.inr (Sum.inr ⟨0, hN⟩))
        (Sum.inr (Sum.inr ⟨m, hm⟩)) := by
      intro m
      induction m with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ m ih =>
        intro hm
        exact Relation.EqvGen.trans _ _ _ (ih (by omega))
          (Relation.EqvGen.rel _ _ ⟨Sum.inr (Sum.inr ⟨m, by omega⟩), rfl, rfl⟩)
    have hall : ∀ j, Relation.EqvGen r (Sum.inr (Sum.inr ⟨0, hN⟩)) j := by
      rintro (i | j | i)
      · exact Relation.EqvGen.trans _ _ _ (hM (mA i).1 (mA i).2)
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨Sum.inl i, rfl, rfl⟩))
      · exact Relation.EqvGen.trans _ _ _ (hM (mZ j).1 (mZ j).2)
          (Relation.EqvGen.rel _ _ ⟨Sum.inr (Sum.inl j), rfl, rfl⟩)
      · exact hM i.1 i.2
    exact fun j j' => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hall j)) (hall j')

end Demands

end Combined.Skel
