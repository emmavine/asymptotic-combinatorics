module

public import Mathlib

@[expose] public section

/-!
# Duplexes in Latin squares: the statement

Rows, columns and symbols of a square of order `n` are all numbered by `Fin n`.
A duplex is a set of cells which meets each row, each column and each symbol exactly twice.
-/

namespace Duplex
open Finset

variable {n : ℕ}

/-- A square: `L i j` is the symbol in row `i` and column `j`. -/
abbrev Square (n : ℕ) := Fin n → Fin n → Fin n

/-- No symbol is repeated in a row, and none is repeated in a column. -/
def IsLatin (L : Square n) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ ∀ j, Function.Injective fun i => L i j

/-- A set of cells with exactly two cells in each row, in each column and on each symbol. -/
def IsDuplex (L : Square n) (D : Finset (Fin n × Fin n)) : Prop :=
  (∀ i, #{c ∈ D | c.1 = i} = 2) ∧ (∀ j, #{c ∈ D | c.2 = j} = 2) ∧
    ∀ s, #{c ∈ D | L c.1 c.2 = s} = 2

/-- **Main statement.** Every Latin square of sufficiently large order has a duplex. -/
def MainTheorem : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : Square n, IsLatin L → ∃ D, IsDuplex L D

/-! ## Small checks -/

/-- A duplex has `2 n` cells. -/
theorem IsDuplex.card {L : Square n} {D : Finset (Fin n × Fin n)} (h : IsDuplex L D) :
    #D = 2 * n := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _)),
    sum_congr rfl fun i _ => h.1 i]
  simp [mul_comm]

/-- The cyclic square of order three, and the cells off its main diagonal. -/
def cyclic : Square 3 := fun i j => i + j

example : IsLatin cyclic := by unfold IsLatin Function.Injective cyclic; decide

example : IsDuplex cyclic {c | c.1 ≠ c.2} := by unfold IsDuplex cyclic; decide

/-- The order one square has no duplex: a threshold is needed. -/
example (L : Square 1) : ¬ ∃ D, IsDuplex L D := by
  rintro ⟨D, h⟩
  have h₁ := h.card
  have h₂ := card_le_univ D
  simp at h₂
  omega

end Duplex
