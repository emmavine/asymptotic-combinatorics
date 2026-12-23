module

public import Audit.Equivalence

/-!
# The definitions are not degenerate

`Set.ncard` and `sSup` return `0` on infinite, empty or unbounded sets. For the sets of the statements this does not
happen: the set of tilings is finite, and for `n ≥ 2` the two sets of values are nonempty and bounded above.
-/

@[expose] public section

open scoped Real
open Finset

namespace RibbonStatement

/-- An `n`-ribbon has `n` cells. -/
lemma card_of_isRibbon {n : ℕ} {s : Finset Cell} (h : IsRibbon n s) : s.card = n := by
  obtain ⟨c, hc, rfl⟩ := h
  have level : ∀ (k : ℕ) (hk : k < n),
      (c ⟨k, hk⟩).1 + (c ⟨k, hk⟩).2 = (c ⟨0, by omega⟩).1 + (c ⟨0, by omega⟩).2 + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rcases hc ⟨k, by omega⟩ hk with e | e <;> rw [e] <;> push_cast <;> omega
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j e
  have hi := level i.val i.isLt
  have hj := level j.val j.isLt
  simp only [Fin.eta] at hi hj
  rw [e] at hi
  exact Fin.ext (by omega)

lemma finite_tilings (n : ℕ) (R : Finset Cell) : {T | IsTiling n R T}.Finite := by
  have h : {T | IsTiling n R T} = (RibbonTilings.tilings n R : Set (Finset (Finset Cell))) := by
    ext T; exact RibbonTilings.mem_tilings.symm
  rw [h]; exact finite_toSet _

/-- The column of height `n` is tileable, so there is a nonempty tileable rectangle. -/
lemma column_tileable (n : ℕ) (hn : 0 < n) : (rect 1 n).Nonempty ∧ 0 < tilingCount n (rect 1 n) := by
  have hne : (rect 1 n).Nonempty := ⟨(0, 0), by simp [rect, hn]⟩
  have hr : IsRibbon n (rect 1 n) := by
    refine ⟨fun i => (0, (i.val : ℤ)), fun i h => Or.inr ?_, ?_⟩
    · simp
    · ext ⟨x, y⟩
      simp only [rect, mem_product, mem_Ico, mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨⟨y.toNat, by omega⟩, by omega, by simp; omega⟩
      · rintro ⟨i, rfl, rfl⟩
        have := i.isLt
        omega
  have ht : IsTiling n (rect 1 n) {rect 1 n} := by
    refine ⟨fun s hs => ?_, ?_, by simp⟩
    · rw [mem_singleton] at hs; rw [hs]; exact hr
    · rw [coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
  exact ⟨hne, (Set.ncard_pos (finite_tilings n _)).2 ⟨_, ht⟩⟩

/-- The set whose supremum is `tau n` is nonempty and bounded above. -/
lemma tau_set (n : ℕ) (hn : 2 ≤ n) :
    let S := {x | ∃ R : Finset Cell, R.Nonempty ∧ 0 < tilingCount n R ∧ x = entropyPerTile n R}
    S.Nonempty ∧ BddAbove S := by
  intro S
  obtain ⟨h1, h2⟩ := column_tileable n (by omega)
  refine ⟨⟨_, rect 1 n, h1, h2, rfl⟩, U n / Real.log 2, ?_⟩
  rintro x ⟨R, hR, -, rfl⟩
  exact finiteBounds.1 n hn R hR

/-- The set whose supremum is `mu n` is nonempty and bounded above. -/
lemma mu_set (n : ℕ) (hn : 2 ≤ n) :
    let S := {x | ∃ a b : ℕ, (rect a b).Nonempty ∧ 0 < tilingCount n (rect a b) ∧
      x = entropyPerTile n (rect a b)}
    S.Nonempty ∧ BddAbove S := by
  intro S
  obtain ⟨h1, h2⟩ := column_tileable n (by omega)
  refine ⟨⟨_, 1, n, h1, h2, rfl⟩, U n / Real.log 2, ?_⟩
  rintro x ⟨a, b, hR, -, rfl⟩
  exact finiteBounds.1 n hn _ hR

/-- In particular `mu n` is positive: it is not the default value of `sSup`. -/
lemma mu_pos (n : ℕ) (hn : 2 ≤ n) : 0 < mu n := by
  refine lt_of_lt_of_le (Real.logb_pos one_lt_two ?_) (finiteBounds.2 n hn).1
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end RibbonStatement
