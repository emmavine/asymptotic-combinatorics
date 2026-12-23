module

public import RuskeySavage.Foundations

@[expose] public section

/-!
# Merging cycles by exchanges, without orientation

`E` is a finite set of *ends*, `τ` sends an end to the other end of the same piece, `g` to the end it is linked
to. These are two involutions without fixed point. Their union is a graph in which every end has degree two,
hence a disjoint union of cycles, and there is a single cycle if and only if this graph is connected: this is
`OneCyc τ g`.

The exchange removes the links `a₁b₁` and `a₂b₂` and adds `a₁a₂` and `b₁b₂`. It does not keep the orientations
If `a₁` and `a₂` are in two different cycles, it merges them.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Equiv Finset

variable {E : Type*}

/-- Elementary steps: go to the other end of the piece, or follow the link. -/
def CycStep (τ g : E → E) (x y : E) : Prop := y = τ x ∨ y = g x

/-- Same cycle, without orientation. -/
def SameCyc (τ g : E → E) : E → E → Prop := Relation.EqvGen (CycStep τ g)

/-- A single cycle. -/
def OneCyc (τ g : E → E) : Prop := ∀ x y, SameCyc τ g x y

/-- The links are an involution without fixed point. -/
structure IsMate (g : E → E) : Prop where
  invol : ∀ x, g (g x) = x
  ne : ∀ x, g x ≠ x

lemma IsMate.inj {g : E → E} (hg : IsMate g) : Function.Injective g := fun x y h => by
  rw [← hg.invol x, h, hg.invol]

section

variable [DecidableEq E]

/-- The exchange on `a₁b₁`, `a₂b₂`: conjugate `g` by the transposition `(b₁ a₂)`. -/
def exch (g : E → E) (b₁ a₂ : E) (x : E) : E := swap b₁ a₂ (g (swap b₁ a₂ x))

lemma IsMate.exch {g : E → E} (hg : IsMate g) (b₁ a₂ : E) : IsMate (exch g b₁ a₂) := by
  refine ⟨fun x => ?_, fun x h => ?_⟩
  · simp [Combined.exch, hg.invol]
  · refine hg.ne (swap b₁ a₂ x) ?_
    have := congrArg (swap b₁ a₂) h
    simpa [Combined.exch] using this

section Exch

variable {g : E → E} {a₁ b₁ a₂ b₂ : E}

lemma exch_out (hg : IsMate g) (h₁ : g a₁ = b₁) (h₂ : g a₂ = b₂) {x : E} (h1 : x ≠ a₁) (h2 : x ≠ b₁)
    (h3 : x ≠ a₂) (h4 : x ≠ b₂) : exch g b₁ a₂ x = g x := by
  unfold exch
  rw [swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne]
  · exact fun h => h1 (hg.inj (h.trans h₁.symm))
  · intro h; exact h4 (by rw [← h₂, ← h, hg.invol])

lemma exch_a₁ (h₁ : g a₁ = b₁) (h1 : a₁ ≠ b₁) (h2 : a₁ ≠ a₂) : exch g b₁ a₂ a₁ = a₂ := by
  unfold exch; rw [swap_apply_of_ne_of_ne h1 h2, h₁, swap_apply_left]

lemma exch_b₁ (h₂ : g a₂ = b₂) (h1 : b₂ ≠ b₁) (h2 : b₂ ≠ a₂) : exch g b₁ a₂ b₁ = b₂ := by
  unfold exch; rw [swap_apply_left, h₂, swap_apply_of_ne_of_ne h1 h2]

end Exch

/-- **A cycle with one link removed stays connected.** If `C` is stable under `τ`, contains `a`, and is stable
under `g` except perhaps at `a`, then `g a ∈ C`. Proof by parity. -/
theorem mem_of_closed [Fintype E] {τ g : E → E} (hτ : IsMate τ) (hg : IsMate g) {a : E}
    (C : Finset E) (ha : a ∈ C) (hCτ : ∀ x ∈ C, τ x ∈ C) (hCg : ∀ x ∈ C, x ≠ a → g x ∈ C) :
    g a ∈ C := by
  by_contra hb
  have h1 : (C.card : ZMod 2) = 0 := by
    have := sum_involution (s := C) (f := fun _ => (1 : ZMod 2)) (fun x _ => τ x)
      (fun _ _ => by decide) (fun x _ _ => hτ.ne x) (fun x hx => hCτ x hx) (fun x _ => hτ.invol x)
    simpa using this
  have h2 : ((C.erase a).card : ZMod 2) = 0 := by
    have := sum_involution (s := C.erase a) (f := fun _ => (1 : ZMod 2)) (fun x _ => g x)
      (fun _ _ => by decide) (fun x _ _ => hg.ne x) (fun x hx => by
        obtain ⟨hxa, hxC⟩ := mem_erase.1 hx
        refine mem_erase.2 ⟨fun h => hb ?_, hCg x hxC hxa⟩
        rw [← h, hg.invol]; exact hxC) (fun x _ => hg.invol x)
    simpa using this
  have h3 : C.card = (C.erase a).card + 1 := (card_erase_add_one ha).symm
  rw [h3, Nat.cast_add, h2] at h1
  exact absurd h1 (by decide)

/-- **The exchange merges two cycles.** Everything that was connected remains so, and `a₁`, `a₂` become
connected. -/
theorem sameCyc_exch [Fintype E] {τ g : E → E} (hτ : IsMate τ) (hg : IsMate g) {a₁ b₁ a₂ b₂ : E}
    (h₁ : g a₁ = b₁) (h₂ : g a₂ = b₂) (hne : ¬ SameCyc τ g a₁ a₂) :
    SameCyc τ (exch g b₁ a₂) a₁ a₂ ∧
      ∀ x y, SameCyc τ g x y → SameCyc τ (exch g b₁ a₂) x y := by
  classical
  have s₁ : SameCyc τ g a₁ b₁ := Relation.EqvGen.rel _ _ (Or.inr h₁.symm)
  have s₂ : SameCyc τ g a₂ b₂ := Relation.EqvGen.rel _ _ (Or.inr h₂.symm)
  have e1 : a₁ ≠ b₁ := fun h => hg.ne a₁ (h₁.trans h.symm)
  have e2 : a₂ ≠ b₂ := fun h => hg.ne a₂ (h₂.trans h.symm)
  have e3 : a₁ ≠ a₂ := fun h => hne (h ▸ Relation.EqvGen.refl _)
  have e4 : a₁ ≠ b₂ := fun h => hne (h ▸ Relation.EqvGen.symm _ _ s₂)
  have e5 : b₁ ≠ a₂ := fun h => hne (h ▸ s₁)
  have e6 : b₁ ≠ b₂ := fun h =>
    hne (Relation.EqvGen.trans _ _ _ s₁ (h ▸ Relation.EqvGen.symm _ _ s₂))
  -- the steps that are kept
  let r : E → E → Prop := fun x y => y = τ x ∨ (y = g x ∧ x ≠ a₁ ∧ x ≠ b₁ ∧ x ≠ a₂ ∧ x ≠ b₂)
  have hr : ∀ x y, Relation.EqvGen r x y → SameCyc τ (exch g b₁ a₂) x y := fun x y h =>
    Relation.EqvGen.mono (fun u v huv => by
      rcases huv with huv | ⟨huv, h1, h2, h3, h4⟩
      · exact Or.inl huv
      · exact Or.inr (by rw [huv, exch_out hg h₁ h₂ h1 h2 h3 h4])) x y h
  have hr' : ∀ x y, Relation.EqvGen r x y → SameCyc τ g x y := fun x y h =>
    Relation.EqvGen.mono (fun u v huv => by
      rcases huv with huv | ⟨huv, -⟩
      · exact Or.inl huv
      · exact Or.inr huv) x y h
  -- each of the two cycles, with its link removed, stays connected
  have key : ∀ a b a' b', g a = b → g a' = b' → ¬ SameCyc τ g a a' →
      (∀ x, x ≠ a → x ≠ b → x ≠ a' → x ≠ b' → x ≠ a₁ ∧ x ≠ b₁ ∧ x ≠ a₂ ∧ x ≠ b₂) →
      Relation.EqvGen r a b := by
    intro a b a' b' h h' hn hx
    have hb := mem_of_closed hτ hg (univ.filter fun x => Relation.EqvGen r a x)
      (mem_filter.2 ⟨mem_univ a, Relation.EqvGen.refl a⟩)
      (fun x hxC => mem_filter.2 ⟨mem_univ _, Relation.EqvGen.trans _ _ _ (mem_filter.1 hxC).2
        (Relation.EqvGen.rel _ _ (Or.inl rfl))⟩)
      (fun x hxC hxa => by
        have hxr := (mem_filter.1 hxC).2
        by_cases hxb : x = b
        · rw [hxb, ← h, hg.invol]
          exact mem_filter.2 ⟨mem_univ _, Relation.EqvGen.refl a⟩
        · have h1 : x ≠ a' := fun h1 => hn (h1 ▸ hr' _ _ hxr)
          have h2 : x ≠ b' := fun h2 => hn (Relation.EqvGen.trans _ _ _ (h2 ▸ hr' _ _ hxr)
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr h'.symm))))
          exact mem_filter.2 ⟨mem_univ _, Relation.EqvGen.trans _ _ _ hxr
            (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hx x hxa hxb h1 h2⟩))⟩)
    rw [h] at hb
    exact (mem_filter.1 hb).2
  have k₁ := hr _ _ (key a₁ b₁ a₂ b₂ h₁ h₂ hne fun x h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
  have k₂ := hr _ _ (key a₂ b₂ a₁ b₁ h₂ h₁ (fun h => hne (Relation.EqvGen.symm _ _ h))
    fun x h1 h2 h3 h4 => ⟨h3, h4, h1, h2⟩)
  refine ⟨Relation.EqvGen.rel _ _ (Or.inr (exch_a₁ h₁ e1 e3).symm), fun x y h => ?_⟩
  induction h with
  | rel x y h =>
    rcases h with h | h
    · exact Relation.EqvGen.rel _ _ (Or.inl h)
    · subst h
      by_cases h1 : x = a₁
      · rw [h1, h₁]; exact k₁
      by_cases h2 : x = b₁
      · rw [h2, ← h₁, hg.invol, h₁]; exact Relation.EqvGen.symm _ _ k₁
      by_cases h3 : x = a₂
      · rw [h3, h₂]; exact k₂
      by_cases h4 : x = b₂
      · rw [h4, ← h₂, hg.invol, h₂]; exact Relation.EqvGen.symm _ _ k₂
      exact Relation.EqvGen.rel _ _ (Or.inr (exch_out hg h₁ h₂ h1 h2 h3 h4).symm)
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **Merging.** `J` is a finite set of possible exchanges, on pairwise disjoint ends. If the cycles of `g` and
the pairs `{a₁ j, a₂ j}` connect everything, some of the exchanges give a single cycle. Every link of the
result is a link of `g`, or one of the two sides `a₁a₂`, `b₁b₂` of an exchange. -/
theorem exists_oneCyc [Fintype E] {κ : Type*} [DecidableEq κ] {τ : E → E} (hτ : IsMate τ)
    (a₁ b₁ a₂ b₂ : κ → E) (J : Finset κ)
    (hdis : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint ({a₁ j, b₁ j, a₂ j, b₂ j} : Finset E)
      {a₁ j', b₁ j', a₂ j', b₂ j'})
    {g : E → E} (hg : IsMate g) (h₁ : ∀ j ∈ J, g (a₁ j) = b₁ j) (h₂ : ∀ j ∈ J, g (a₂ j) = b₂ j)
    (hconn : ∀ x y, Relation.EqvGen
      (fun x y => CycStep τ g x y ∨ ∃ j ∈ J, x = a₁ j ∧ y = a₂ j) x y) :
    ∃ g' : E → E, IsMate g' ∧ OneCyc τ g' ∧ ∀ x, g' x = g x ∨ ∃ j ∈ J,
      s(x, g' x) = s(a₁ j, a₂ j) ∨ s(x, g' x) = s(b₁ j, b₂ j) := by
  classical
  induction J using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨g, hg, fun x y => Relation.EqvGen.mono (fun u v huv => ?_) x y (hconn x y),
      fun x => Or.inl rfl⟩
    rcases huv with huv | ⟨j, hj, -⟩
    · exact huv
    · exact absurd hj (notMem_empty j)
  | @insert j₀ J hj₀ ih =>
    have hdis' : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint ({a₁ j, b₁ j, a₂ j, b₂ j} : Finset E)
        {a₁ j', b₁ j', a₂ j', b₂ j'} := fun j hj j' hj' =>
      hdis j (mem_insert_of_mem hj) j' (mem_insert_of_mem hj')
    have g₁ := h₁ j₀ (mem_insert_self _ _)
    have g₂ := h₂ j₀ (mem_insert_self _ _)
    by_cases hc : SameCyc τ g (a₁ j₀) (a₂ j₀)
    · -- nothing to do for `j₀`
      have hconn' : ∀ x y, Relation.EqvGen
          (fun x y => CycStep τ g x y ∨ ∃ j ∈ J, x = a₁ j ∧ y = a₂ j) x y := by
        intro x y
        have hsub : ∀ u v, SameCyc τ g u v → Relation.EqvGen
            (fun x y => CycStep τ g x y ∨ ∃ j ∈ J, x = a₁ j ∧ y = a₂ j) u v := fun u v h =>
          Relation.EqvGen.mono (fun _ _ h => Or.inl h) u v h
        induction hconn x y with
        | rel u v huv =>
          rcases huv with huv | ⟨j, hj, rfl, rfl⟩
          · exact Relation.EqvGen.rel _ _ (Or.inl huv)
          · rcases mem_insert.1 hj with rfl | hj
            · exact hsub _ _ hc
            · exact Relation.EqvGen.rel _ _ (Or.inr ⟨j, hj, rfl, rfl⟩)
        | refl u => exact Relation.EqvGen.refl u
        | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      obtain ⟨g', hg', hc', hl⟩ := ih hdis' hg (fun j hj => h₁ j (mem_insert_of_mem hj))
        (fun j hj => h₂ j (mem_insert_of_mem hj)) hconn'
      exact ⟨g', hg', hc', fun x => (hl x).imp_right
        fun ⟨j, hj, h⟩ => ⟨j, mem_insert_of_mem hj, h⟩⟩
    · -- exchange
      obtain ⟨hj, hkeep⟩ := sameCyc_exch hτ hg g₁ g₂ hc
      set g₀ := exch g (b₁ j₀) (a₂ j₀) with hg₀
      have hconn' : ∀ x y, Relation.EqvGen
          (fun x y => CycStep τ g₀ x y ∨ ∃ j ∈ J, x = a₁ j ∧ y = a₂ j) x y := by
        intro x y
        have hsub : ∀ u v, SameCyc τ g₀ u v → Relation.EqvGen
            (fun x y => CycStep τ g₀ x y ∨ ∃ j ∈ J, x = a₁ j ∧ y = a₂ j) u v := fun u v h =>
          Relation.EqvGen.mono (fun _ _ h => Or.inl h) u v h
        induction hconn x y with
        | rel u v huv =>
          rcases huv with huv | ⟨j, hj', rfl, rfl⟩
          · exact hsub _ _ (hkeep _ _ (Relation.EqvGen.rel _ _ huv))
          · rcases mem_insert.1 hj' with rfl | hj'
            · exact hsub _ _ hj
            · exact Relation.EqvGen.rel _ _ (Or.inr ⟨j, hj', rfl, rfl⟩)
        | refl u => exact Relation.EqvGen.refl u
        | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      -- `g₀` and `g` coincide outside the four ends of `j₀`
      have hout : ∀ x, x ∉ ({a₁ j₀, b₁ j₀, a₂ j₀, b₂ j₀} : Finset E) → g₀ x = g x := by
        intro x hx
        simp only [mem_insert, mem_singleton, not_or] at hx
        exact exch_out hg g₁ g₂ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
      have hoff : ∀ j ∈ J, ∀ x ∈ ({a₁ j, b₁ j, a₂ j, b₂ j} : Finset E), g₀ x = g x :=
        fun j hj x hx => hout x (Finset.disjoint_left.1 (hdis j (mem_insert_of_mem hj) j₀
          (mem_insert_self _ _) (fun h => hj₀ (h ▸ hj))) hx)
      obtain ⟨g', hg', hc', hl⟩ := ih hdis' (hg.exch _ _)
        (fun j hj => (hoff j hj _ (by simp)).trans (h₁ j (mem_insert_of_mem hj)))
        (fun j hj => (hoff j hj _ (by simp)).trans (h₂ j (mem_insert_of_mem hj))) hconn'
      refine ⟨g', hg', hc', fun x => ?_⟩
      rcases hl x with h | ⟨j, hj, h⟩
      · rw [h]
        by_cases hx : x ∈ ({a₁ j₀, b₁ j₀, a₂ j₀, b₂ j₀} : Finset E)
        · right
          have e1 : a₁ j₀ ≠ b₁ j₀ := fun h => hg.ne _ (g₁.trans h.symm)
          have e3 : a₁ j₀ ≠ a₂ j₀ := fun h => hc (h ▸ Relation.EqvGen.refl _)
          have e2 : b₂ j₀ ≠ a₂ j₀ := fun h => hg.ne _ (g₂.trans h)
          have e6 : b₂ j₀ ≠ b₁ j₀ := fun h => e3 (hg.inj ((g₁.trans h.symm).trans g₂.symm))
          have f1 : g₀ (a₁ j₀) = a₂ j₀ := exch_a₁ g₁ e1 e3
          have f2 : g₀ (b₁ j₀) = b₂ j₀ := exch_b₁ g₂ e6 e2
          have hm := hg.exch (b₁ j₀) (a₂ j₀)
          have f3 : g₀ (a₂ j₀) = a₁ j₀ := by rw [← f1]; exact hm.invol _
          have f4 : g₀ (b₂ j₀) = b₁ j₀ := by rw [← f2]; exact hm.invol _
          refine ⟨j₀, mem_insert_self _ _, ?_⟩
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Or.inl (Sym2.congr_right.2 f1)
          · exact Or.inr (Sym2.congr_right.2 f2)
          · exact Or.inl ((Sym2.congr_right.2 f3).trans Sym2.eq_swap)
          · exact Or.inr ((Sym2.congr_right.2 f4).trans Sym2.eq_swap)
        · exact Or.inl (hout x hx)
      · exact Or.inr ⟨j, mem_insert_of_mem hj, h⟩

end

end Combined
