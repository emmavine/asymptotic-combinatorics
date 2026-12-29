module

public import Mathlib
public import Decomp.Commutator.Tables

@[expose] public section

/-!
# The local words of a connecting path

A path of the commutator goes from a triple `(pair b)ᶜ` with the marker of the copy `i` to a pair `pair a` with the marker
of the copy `i+1`. Its seven central steps only move nine positions: two pads (`0, 1`), the old marker (`2`), the new
marker (`3`) and the five working positions (`4, …, 8`). They alternate four deletions and three insertions.
-/

namespace Decomp.Commutator

/-- The working position `p` as a local position. -/
def work (p : Fin 5) : Fin 9 := ⟨p + 4, by omega⟩

/-- The pads used by the path: `2 - |pair a ∩ pair b|` of them. -/
def pads (a b : Fin 10) : List (Fin 9) := [0, 1].take (2 - (pair a ∩ pair b).card)

/-- The deletions: the pads, the old marker, then the positions leaving the triple. -/
def dels (a b : Fin 10) : List (Fin 9) :=
  pads a b ++ 2 :: ((List.finRange 5).filter fun p => p ∉ pair a ∧ p ∉ pair b).map work

/-- The insertions: the new marker, the positions entering the pair, then the pads. -/
def inss (a b : Fin 10) : List (Fin 9) :=
  3 :: (((List.finRange 5).filter fun p => p ∈ pair a ∧ p ∈ pair b).map work ++ pads a b)

/-- The local word before the seven central steps. -/
def startWord (b : Fin 10) : Finset (Fin 9) := {0, 1, 2} ∪ (pair b)ᶜ.image work

/-- The local word after the seven central steps. -/
def endWord (a : Fin 10) : Finset (Fin 9) := {0, 1, 3} ∪ (pair a).image work

/-- The local word after `j` central steps. -/
def localWord (a b : Fin 10) : ℕ → Finset (Fin 9)
  | 0 => startWord b
  | j + 1 => if j % 2 = 0 then (localWord a b j).erase ((dels a b).getD (j / 2) 0)
      else insert ((inss a b).getD (j / 2) 0) (localWord a b j)

theorem localWord_last : ∀ a b, localWord a b 7 = endWord a := by decide +kernel

theorem localWord_card : ∀ a b, ∀ j : Fin 8, (localWord a b j).card = if (j : ℕ) % 2 = 0 then 6 else 5 := by
  decide +kernel

theorem localWord_step : ∀ a b, ∀ j : Fin 7, localWord a b j ⊆ localWord a b (j + 1) ∨
    localWord a b (j + 1) ⊆ localWord a b j := by decide +kernel

/-- The local words of a path are distinct. -/
theorem localWord_injective : ∀ a b, ∀ j j' : Fin 8, localWord a b j = localWord a b j' → j = j' := by
  decide +kernel

theorem pair_injective : ∀ a a', pair a = pair a' → a = a' := by decide +kernel

theorem pair_ne_compl : ∀ a b, pair a ≠ (pair b)ᶜ := by decide +kernel

theorem pair_card : ∀ a, (pair a).card = 2 := by decide +kernel

end Decomp.Commutator
