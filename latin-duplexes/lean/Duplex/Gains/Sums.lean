module

public import Duplex.Gains.Isolated
public import Duplex.Words.Expansion

@[expose] public section

/-!
# The sum over the words of triples

The sum over the words of `j` rows is the sum of the layers, and the charge is the product over `ones (tally f)`.
-/

namespace Duplex.Gains
open Finset NearTransversals NearTransversals.Reveal PerfectCovers PerfectCovers.Full
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {p : Box n → ℝ} {c : Coord n → ℝ}

theorem tally_owners {j : ℕ} (f : Fin j → Box n) (v : Coord n) : Words.tally f v = #(owners (tri f) v) := by
  obtain ⟨i, x⟩ := v
  rw [Words.tally, Finsupp.finsetSum_apply, owners, card_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [Words.spots_apply]
  simp [tri]

/-- The letters of multiplicity one, row by row. -/
theorem charge_ones {j : ℕ} (c : Coord n → ℝ) (f : Fin j → Box n) :
    ∏ v ∈ Words.ones (Words.tally f), c v = charge c f := by
  rw [charge, prod_comm' (t' := Words.ones (Words.tally f)) (s' := fun v => owners (tri f) v) (by
    intro i v
    rw [Words.ones, mem_filter, tally_owners, mem_lone, mem_owners]
    simp only [mem_univ, true_and])]
  refine prod_congr rfl fun v hv => ?_
  rw [prod_const, ← tally_owners, (mem_filter.mp hv).2, pow_one]

/-- The rows of the isolated pairs are in even number. -/
theorem twins_even (N : ℕ) : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = N →
    ∀ f : I → Box n, ∃ l, #(twins f) = 2 * l := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro I _ _ h f
    rcases (twins f).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · exact ⟨0, by rw [h0]; rfl⟩
    · obtain ⟨j, hj⟩ := twin_bound (mem_filter.mp hi).2
      have hr := card_rest hj.1
      obtain ⟨l, hl⟩ := ih (Fintype.card (Rest (i, j))) (by omega) (Rest (i, j)) rfl (cut (i, j) f)
      exact ⟨l + 1, by rw [hj.twins_card, hl]; ring⟩

theorem sum_layers {I : Type} [Fintype I] [DecidableEq I] :
    ∑ f : I → Box n, (∏ i, p (f i)) * charge c f = ∑ l ∈ range (Fintype.card I / 2 + 1), layer p c I l := by
  simp only [layer]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  obtain ⟨l, hl⟩ := twins_even _ I rfl f
  have h1 : #(twins f) ≤ Fintype.card I := card_le_univ _
  rw [sum_eq_single l (fun k _ hk => if_neg (by omega)) (fun h => absurd (mem_range.mpr (by omega)) h), if_pos hl]

/-- With no row the sum is one. -/
theorem layer_empty (I : Type) [Fintype I] [DecidableEq I] (h : Fintype.card I = 0) : layer p c I 0 = 1 := by
  have : IsEmpty I := Fintype.card_eq_zero_iff.mp h
  have h1 : Free (default : I → Box n) := fun i => isEmptyElim i
  rw [layer_zero, Fintype.sum_unique, if_pos h1]
  simp [charge]

end

end Duplex.Gains
