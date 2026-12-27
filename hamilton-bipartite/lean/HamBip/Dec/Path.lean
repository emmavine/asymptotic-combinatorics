module

public import HamBip.Dec.Lines

/-!
# The paths of a pair of lines outside a cell

* `hit1_le`: the lemma `hit_le` of `HamiltonDecompositions`, when the bound for one edge is known only for the edges which arrive at the given
  point `h₀`;
* `Reach.hit2`: the arrival of a path which is not long, seen one edge earlier.
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem)
open HamiltonDecompositions.Crs (Reach PM longP hitP Inv)
open HamiltonDecompositions.LH (Dj inv_of_mem ne_of_mem)
open scoped Classical

noncomputable section

section
variable {α : Type} [Fintype α] [DecidableEq α] {B S : Finset α} {V G M : Perm α} {h₀ : α}

/-- **The arrival of a path.** The path of `y` ends at `w`. Either `y` is the last point before `w`, and the edge of `y` arrives at
`V w`; or the last edge but one arrives at `V (G (V w))`. -/
theorem hit2 (hV : ∀ x, V (V x) = x) (hG : ∀ x, G (G x) = x) {y w : α} (h : Reach V G B y w) :
    ∀ s, ¬longP V G B s y → y = G (V w) ∨ hitP V G B (V (G (V w))) s y := by
  induction h with
  | @base y _ => intro s _; left; rw [hV, hG]
  | @step y w hb _ ih =>
    intro s hs
    cases s with
    | zero => exact absurd trivial hs
    | succ s =>
      right
      rcases ih s fun h => hs ⟨hb, h⟩ with e | e
      · left; rw [← e, hV]
      · exact .inr ⟨hb, e⟩

/-- `G` contains the edges of `l`. -/
def Cn (l : List (α × α)) (G : Perm α) : Prop := ∀ e ∈ l, G e.1 = e.2

/-- In the family `Z`, the edge from `y` to `h₀` has probability at most `δ` given at most `ℓ` other edges. -/
def EP1 {β : Type*} (Z : Finset β) (Gf : β → Perm α) (T : Finset α) (h₀ : α) (δ : ℝ) (ℓ : ℕ) : Prop :=
  ∀ (l : List (α × α)) (y : α), l.length < ℓ → l.Pairwise Dj → (∀ e ∈ l, e.1 ∈ T ∧ e.2 ∈ T ∧ e.1 ≠ e.2) → y ∈ T → h₀ ∈ T →
    y ≠ h₀ → (∀ e ∈ l, Dj (y, h₀) e) →
      ((Z.filter fun τ => Cn ((y, h₀) :: l) (Gf τ)).card : ℝ) ≤ δ * (Z.filter fun τ => Cn l (Gf τ)).card

/-- **The probability of a hit.** -/
theorem hit1_le {β : Type*} {Z : Finset β} {Gf : β → Perm α} {δ : ℝ} {ℓ : ℕ} (hδ : 0 ≤ δ) (hV : V ∈ mOn S)
    (hG : ∀ τ ∈ Z, Gf τ ∈ mOn (S \ B)) (hEP : EP1 Z Gf (S \ B) h₀ δ ℓ) :
    ∀ (s : ℕ) (l : List (α × α)) (y : α), l.length + s ≤ ℓ → Inv V B S l y →
      ((Z.filter fun τ => Cn l (Gf τ) ∧ hitP V (Gf τ) B h₀ s y).card : ℝ) ≤
        s * δ * (Z.filter fun τ => Cn l (Gf τ)).card := by
  intro s
  induction s with
  | zero =>
    intro l y _ _
    rw [filter_false_of_mem fun τ _ h => h.2]
    simp
  | succ s ih =>
    intro l y hl hinv
    set Zl := Z.filter fun τ => Cn l (Gf τ) with hZl
    set P₁ := Zl.filter fun τ => Gf τ y = h₀ with hP₁
    set P₂ := Zl.filter fun τ => V (Gf τ y) ∉ B ∧ hitP V (Gf τ) B h₀ s (V (Gf τ y)) with hP₂
    have hsplit : (Z.filter fun τ => Cn l (Gf τ) ∧ hitP V (Gf τ) B h₀ (s + 1) y) ⊆ P₁ ∪ P₂ := by
      intro τ hτ
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hτ
      have h4 : τ ∈ Zl := mem_filter.2 ⟨h1, h2⟩
      rcases h3 with h3 | h3
      · exact mem_union_left _ (mem_filter.2 ⟨h4, h3⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h4, h3⟩)
    have hcons : ∀ (z : α), (Zl.filter fun τ => Gf τ y = z) = Z.filter fun τ => Cn ((y, z) :: l) (Gf τ) := by
      intro z
      ext τ
      rw [mem_filter, mem_filter, mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        exacts [h3, h2 e he]
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun e he => h2 e (List.mem_cons_of_mem _ he)⟩, h2 _ List.mem_cons_self⟩
    have hocc : ∀ τ ∈ Zl, Gf τ y ∈ S \ B ∧ y ≠ Gf τ y ∧ ∀ e ∈ l, Dj (y, Gf τ y) e := fun τ hτ =>
      hinv.newEdge (hG τ (mem_filter.1 hτ).1) (mem_filter.1 hτ).2
    have b1 : (P₁.card : ℝ) ≤ δ * Zl.card := by
      rcases P₁.eq_empty_or_nonempty with h0 | ⟨τ, hτ⟩
      · rw [h0, card_empty, Nat.cast_zero]; exact mul_nonneg hδ (Nat.cast_nonneg _)
      · obtain ⟨hτ, h1⟩ := mem_filter.1 hτ
        obtain ⟨g1, g2, g3⟩ := hocc τ hτ
        rw [h1] at g1 g2 g3
        rw [hP₁, hcons]
        exact hEP l y (by omega) hinv.dj hinv.pts hinv.mem g1 g2 g3
    have b2 : (P₂.card : ℝ) ≤ s * δ * Zl.card := by
      have h1 : P₂.card = ∑ z : α, (P₂.filter fun τ => Gf τ y = z).card :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      have h2 : Zl.card = ∑ z : α, (Zl.filter fun τ => Gf τ y = z).card :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      rw [h1, h2]
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rcases (P₂.filter fun τ => Gf τ y = z).eq_empty_or_nonempty with h0 | ⟨τ, hτ⟩
      · rw [h0, card_empty, Nat.cast_zero]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) (Nat.cast_nonneg _)
      · obtain ⟨hτ, h3⟩ := mem_filter.1 hτ
        obtain ⟨hτ, h4, _⟩ := mem_filter.1 hτ
        have hn := hinv.next hV (hG τ (mem_filter.1 hτ).1) (mem_filter.1 hτ).2 h4
        rw [h3] at hn
        have h5 := ih ((y, z) :: l) (V z) (by rw [List.length_cons]; omega) hn
        rw [hcons]
        refine le_trans (Nat.cast_le.2 (card_le_card fun τ' hτ' => ?_)) h5
        obtain ⟨hτ', h6⟩ := mem_filter.1 hτ'
        obtain ⟨hτ', _, h7⟩ := mem_filter.1 hτ'
        have h8 : τ' ∈ Zl.filter fun τ => Gf τ y = z := mem_filter.2 ⟨hτ', h6⟩
        rw [hcons] at h8
        obtain ⟨h9, h10⟩ := mem_filter.1 h8
        exact mem_filter.2 ⟨h9, h10, by rw [h6] at h7; exact h7⟩
    have h3 : ((Z.filter fun τ => Cn l (Gf τ) ∧ hitP V (Gf τ) B h₀ (s + 1) y).card : ℝ) ≤ P₁.card + P₂.card := by
      exact_mod_cast (card_le_card hsplit).trans (card_union_le _ _)
    refine h3.trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    push_cast; ring

/-- `hit1_le` from the start of a path. -/
theorem hit1_start {β : Type*} {Z : Finset β} {Gf : β → Perm α} {δ : ℝ} {ℓ : ℕ} (hδ : 0 ≤ δ) (hV : V ∈ mOn S)
    (hG : ∀ τ ∈ Z, Gf τ ∈ mOn (S \ B)) (hEP : EP1 Z Gf (S \ B) h₀ δ ℓ) (y : α) (hy : Inv V B S [] y) :
    ((Z.filter fun τ => hitP V (Gf τ) B h₀ ℓ y).card : ℝ) ≤ ℓ * δ * Z.card := by
  have h := hit1_le hδ hV hG hEP ℓ [] y (by simp) hy
  refine le_trans (Nat.cast_le.2 (card_le_card fun τ hτ => ?_)) (h.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (card_le_card (filter_subset _ _))) (mul_nonneg (Nat.cast_nonneg _) hδ)))
  obtain ⟨h1, h2⟩ := mem_filter.1 hτ
  exact mem_filter.2 ⟨h1, fun e he => absurd he List.not_mem_nil, h2⟩

end

end

end HamBip.Dec
