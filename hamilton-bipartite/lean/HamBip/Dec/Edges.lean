module

public import HamBip.Long.Edge

/-!
# One more edge, given other edges

`pre r₁ r₂ S`: the bijections which close `r₁` and `r₂` and contain the edges of `S`. A proportion at most `C / (κ - |S| - 1)` of them
contains a given edge (`edge_given`).
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open HamBip.LongC (sub long_sub)
open scoped Classical

noncomputable section

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The bijections which close `r₁` and `r₂` and contain the edges of `S`. -/
def pre (r₁ r₂ : Y ≃ X) (S : Finset (X × Y)) : Finset (X ≃ Y) := (Clo r₁ r₂).filter fun σ => ∀ e ∈ S, σ e.1 = e.2

theorem mem_pre {r₁ r₂ : Y ≃ X} {S : Finset (X × Y)} {σ : X ≃ Y} :
    σ ∈ pre r₁ r₂ S ↔ (Long (σ.trans r₁) ∧ Long (σ.trans r₂)) ∧ ∀ e ∈ S, σ e.1 = e.2 := by
  unfold pre Clo; rw [mem_filter, mem_filter, and_iff_right (mem_univ _)]

variable {x₀ : X} {y₀ : Y}

/-- `σ` without the edge `x₀ y₀`. -/
def rsub (σ : X ≃ Y) (h : σ x₀ = y₀) : {x // x ≠ x₀} ≃ {y // y ≠ y₀} :=
  σ.subtypeEquiv fun x => by rw [← h]; exact (σ.injective.ne_iff).symm

/-- `σ'` with the edge `x₀ y₀`. -/
def radd (σ : {x // x ≠ x₀} ≃ {y // y ≠ y₀}) : X ≃ Y where
  toFun x := if h : x = x₀ then y₀ else (σ ⟨x, h⟩).1
  invFun y := if h : y = y₀ then x₀ else (σ.symm ⟨y, h⟩).1
  left_inv x := by
    by_cases h : x = x₀
    · simp [h]
    · have := (σ ⟨x, h⟩).2
      simp [h, this]
  right_inv y := by
    by_cases h : y = y₀
    · simp [h]
    · have := (σ.symm ⟨y, h⟩).2
      simp [h, this]

theorem radd_self (σ : {x // x ≠ x₀} ≃ {y // y ≠ y₀}) : radd σ x₀ = y₀ := by simp [radd]
theorem radd_of (σ : {x // x ≠ x₀} ≃ {y // y ≠ y₀}) (x : {x // x ≠ x₀}) : radd σ x.1 = (σ x).1 := by
  have := x.2
  simp [radd, this]

/-- `r` when the edge `x₀ y₀` is contracted. -/
def rcon (r : Y ≃ X) (x₀ : X) (y₀ : Y) : {y // y ≠ y₀} ≃ {x // x ≠ x₀} :=
  (r.trans (swap x₀ (r y₀))).subtypeEquiv fun y => by
    have e : (r.trans (swap x₀ (r y₀))) y₀ = x₀ := swap_apply_right _ _
    rw [← not_iff_not, not_not, not_not]
    exact ⟨fun h => by rw [h]; exact e, fun h => (r.trans (swap x₀ (r y₀))).injective (h.trans e.symm)⟩

/-- **Contraction of an edge.** -/
theorem long_rcon (r : Y ≃ X) (h0 : r y₀ ≠ x₀) (σ : X ≃ Y) (h : σ x₀ = y₀) :
    Long (σ.trans r) ↔ Long ((rsub σ h).trans (rcon r x₀ y₀)) := by
  have a : (σ.trans r : Perm X) x₀ ≠ x₀ := by rw [Equiv.trans_apply, h]; exact h0
  rw [long_sub (σ := (σ.trans r : Perm X)) a]
  refine iff_of_eq (congrArg Long (Equiv.ext fun x => Subtype.ext ?_))
  change swap x₀ (r (σ x₀)) (r (σ x.1)) = swap x₀ (r y₀) (r (σ x.1))
  rw [h]

theorem not_long {r : Y ≃ X} (h2 : 2 ≤ Fintype.card X) (h0 : r y₀ = x₀) {σ : X ≃ Y} (h : σ x₀ = y₀) : ¬Long (σ.trans r) := by
  intro hl
  exact LongCycle.Long.apply_ne (σ := (σ.trans r : Perm X)) h2 hl x₀ (by rw [Equiv.trans_apply, h, h0])

/-- The remaining edges. -/
def esub (S : Finset (X × Y)) (x₀ : X) (y₀ : Y) : Finset ({x // x ≠ x₀} × {y // y ≠ y₀}) := univ.filter fun e => (e.1.1, e.2.1) ∈ S

theorem card_esub {S : Finset (X × Y)} (h : (x₀, y₀) ∈ S) : (esub S x₀ y₀).card + 1 ≤ S.card := by
  have : (esub S x₀ y₀).card ≤ (S.erase (x₀, y₀)).card := by
    refine card_le_card_of_injOn (fun e => (e.1.1, e.2.1)) (fun e he => ?_) fun e _ f _ q => ?_
    · exact mem_coe.2 (mem_erase.2 ⟨fun q => e.1.2 (congrArg Prod.fst q), (mem_filter.1 (mem_coe.1 he)).2⟩)
    · exact Prod.ext (Subtype.ext (congrArg Prod.fst q)) (Subtype.ext (congrArg Prod.snd q))
  rw [card_erase_of_mem h] at this
  have := card_pos.2 ⟨_, h⟩
  omega

/-- The number of the bijections, after a contraction. -/
theorem card_pre {r₁ r₂ : Y ≃ X} {S : Finset (X × Y)} (h2 : 2 ≤ Fintype.card X) (h : (x₀, y₀) ∈ S)
    (hS : ∀ e ∈ S, (e.1 = x₀ ↔ e.2 = y₀)) : (pre r₁ r₂ S).card =
      if r₁ y₀ ≠ x₀ ∧ r₂ y₀ ≠ x₀ then (pre (rcon r₁ x₀ y₀) (rcon r₂ x₀ y₀) (esub S x₀ y₀)).card else 0 := by
  split_ifs with h0
  · refine card_bij' (fun σ hσ => rsub σ ((mem_pre.1 hσ).2 _ h)) (fun σ _ => radd σ) (fun σ hσ => ?_) (fun σ hσ => ?_)
      (fun σ hσ => ?_) fun σ hσ => ?_
    · obtain ⟨⟨a, b⟩, c⟩ := mem_pre.1 hσ
      exact mem_pre.2 ⟨⟨(long_rcon r₁ h0.1 σ (c _ h)).1 a, (long_rcon r₂ h0.2 σ (c _ h)).1 b⟩,
        fun e he => Subtype.ext (c _ (mem_filter.1 he).2)⟩
    · obtain ⟨⟨a, b⟩, c⟩ := mem_pre.1 hσ
      have e : rsub (radd σ) (radd_self σ) = σ := Equiv.ext fun x => Subtype.ext (radd_of σ x)
      refine mem_pre.2 ⟨⟨(long_rcon r₁ h0.1 _ (radd_self σ)).2 (by rw [e]; exact a), (long_rcon r₂ h0.2 _ (radd_self σ)).2 (by rw [e]; exact b)⟩,
        fun e he => ?_⟩
      by_cases h1 : e.1 = x₀
      · rw [h1, radd_self, (hS e he).1 h1]
      · have h3 : e.2 ≠ y₀ := fun q => h1 ((hS e he).2 q)
        have := c (⟨e.1, h1⟩, ⟨e.2, h3⟩) (mem_filter.2 ⟨mem_univ _, he⟩)
        rw [radd_of σ ⟨e.1, h1⟩, this]
    · refine Equiv.ext fun x => ?_
      by_cases h1 : x = x₀
      · rw [h1, radd_self]; exact ((mem_pre.1 hσ).2 _ h).symm
      · exact radd_of _ ⟨x, h1⟩
    · exact Equiv.ext fun x => Subtype.ext (radd_of σ x)
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro σ hσ
    obtain ⟨⟨a, b⟩, c⟩ := mem_pre.1 hσ
    rw [not_and_or, not_not, not_not] at h0
    rcases h0 with h0 | h0
    · exact not_long h2 h0 (c _ h) a
    · exact not_long h2 h0 (c _ h) b

end

/-- **One more edge.** -/
theorem edge_given (hE : EdgeProb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℕ) (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (r₁ r₂ : Y ≃ X) (S : Finset (X × Y)) (x : X) (y : Y), S.card ≤ s → (∀ e ∈ S, e.1 ≠ x) →
      ((Fintype.card X : ℝ) - s - 1) * (pre r₁ r₂ (insert (x, y) S)).card ≤ C * (pre r₁ r₂ S).card := by
  obtain ⟨C, C0, H⟩ := hE
  refine ⟨1 + C, by linarith, fun s => ?_⟩
  induction s with
  | zero =>
    intro X Y _ _ _ _ r₁ r₂ S x y hS _
    obtain rfl : S = ∅ := card_eq_zero.1 (by omega)
    have e0 : pre r₁ r₂ (∅ : Finset (X × Y)) = Clo r₁ r₂ := filter_true_of_mem fun σ _ e he => absurd he (notMem_empty e)
    have e1 : pre r₁ r₂ (insert (x, y) ∅) = (Clo r₁ r₂).filter fun g => g x = y := by
      unfold pre; refine filter_congr fun σ _ => ?_; simp
    rw [e0, e1, Nat.cast_zero, sub_zero]
    set a : ℝ := (((Clo r₁ r₂).filter fun g => g x = y).card : ℝ) with ha
    set b : ℝ := ((Clo r₁ r₂).card : ℝ) with hb
    have a0 : 0 ≤ a := Nat.cast_nonneg _
    have b0 : 0 ≤ b := Nat.cast_nonneg _
    have ab : a ≤ b := by rw [ha, hb]; exact_mod_cast card_le_card (filter_subset _ _)
    by_cases h2 : 2 ≤ Fintype.card X
    · obtain ⟨h3, h4⟩ := H X Y r₁ r₂ x y h2
      by_cases h5 : x = r₁ y ∨ x = r₂ y
      · have : a = 0 := by
          rw [ha, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
          exact fun g hg => h3 h5 g hg
        rw [this, mul_zero]; positivity
      · rw [not_or] at h5
        obtain ⟨h6, h7⟩ := h4 h5.1 h5.2
        by_cases h8 : dif r₁ r₂ x = x
        · have := h6 (.inl h8)
          have : ((Fintype.card X : ℝ) - 1) * a = b := by
            rw [ha, hb, ← this, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
          rw [this]; nlinarith
        · have m1 : (1 : ℝ) ≤ mov r₁ r₂ := by
            exact_mod_cast card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, h8⟩⟩
          have := (le_mul_of_one_le_right (abs_nonneg _) m1).trans h7
          have := (abs_le.1 this).2
          linarith
    · have : (Fintype.card X : ℝ) ≤ 1 := by exact_mod_cast (by omega : Fintype.card X ≤ 1)
      nlinarith
  | succ s ih =>
    intro X Y _ _ _ _ r₁ r₂ S x y hS hx
    have R0 : 0 ≤ (1 + C) * ((pre r₁ r₂ S).card : ℝ) := by positivity
    rcases le_or_gt (Fintype.card X : ℝ) ((s + 1 : ℕ) + 1) with hk | hk
    · refine le_trans ?_ R0
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    rcases S.eq_empty_or_nonempty with h0 | ⟨⟨x₀, y₀⟩, h0⟩
    · -- no edge
      have := ih X Y r₁ r₂ S x y (by rw [h0, card_empty]; omega) hx
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) this
      push_cast; linarith
    by_cases zero : pre r₁ r₂ (insert (x, y) S) = ∅
    · rw [zero, card_empty, Nat.cast_zero, mul_zero]; exact R0
    obtain ⟨σ, hσ⟩ := nonempty_iff_ne_empty.2 zero
    have hσ := (mem_pre.1 hσ).2
    have h2 : 2 ≤ Fintype.card X := by
      have : (1 : ℝ) < Fintype.card X := by push_cast at hk; linarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg s]
      exact_mod_cast this
    have cons : ∀ e ∈ insert (x, y) S, (e.1 = x₀ ↔ e.2 = y₀) := by
      intro e he
      have h00 : σ x₀ = y₀ := hσ (x₀, y₀) (mem_insert_of_mem h0)
      rw [← hσ e he, ← h00]
      exact σ.injective.eq_iff.symm
    have xx : x ≠ x₀ := fun e => hx _ h0 e.symm
    have yy : y ≠ y₀ := fun e => xx ((cons _ (mem_insert_self _ _)).2 e)
    rw [card_pre h2 (mem_insert_of_mem h0) cons, card_pre h2 h0 fun e he => cons e (mem_insert_of_mem he)]
    split_ifs with h3
    · have ins : esub (insert (x, y) S) x₀ y₀ = insert (⟨x, xx⟩, ⟨y, yy⟩) (esub S x₀ y₀) := by
        ext e
        unfold esub
        rw [mem_filter, mem_insert, mem_insert, mem_filter]
        refine and_iff_right (mem_univ _) |>.trans (or_congr ⟨fun q => ?_, fun q => ?_⟩ ⟨fun q => ⟨mem_univ _, q⟩, fun q => q.2⟩)
        · exact Prod.ext (Subtype.ext (congrArg Prod.fst q)) (Subtype.ext (congrArg Prod.snd q))
        · rw [q]
      rw [ins]
      have := ih {x // x ≠ x₀} {y // y ≠ y₀} (rcon r₁ x₀ y₀) (rcon r₂ x₀ y₀) (esub S x₀ y₀) ⟨x, xx⟩ ⟨y, yy⟩
        (by have := card_esub h0; omega) fun e he q => hx _ (mem_filter.1 he).2 (congrArg Subtype.val q)
      rw [LongC.card_sub, Nat.cast_sub (by omega), Nat.cast_one] at this
      refine le_trans (le_of_eq ?_) this
      push_cast; ring
    · simp

end

end HamBip.Dec
