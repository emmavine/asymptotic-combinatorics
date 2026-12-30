module

public import PerfectCovers.Binary.Statement

@[expose] public section

/-! A model for the exact character contributions and the remaining uniform estimates. -/

namespace PerfectCovers.Binary

open NearTransversals Finset
open scoped Classical

noncomputable section

def LatinLaw : Prop :=
  ∀ n q : ℕ, ∀ a : Fin n ≃ Layer q, ∀ S : Finset (ZMod q), IsLatin (square a S)

def CharacterPack : Prop :=
  ∀ n : ℕ, 0 < n → ∀ q : ℕ, Odd q → ∀ a : Fin n ≃ Layer q, ∀ S : Finset (ZMod q),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → 4 * (S.card:ℝ) / n ≤ ε →
      ∀ B : Finset (Point n), Representatives (graph (square a S)) ε AllBlocks B →
        ∃ D ⊆ B, D.card = n ∧
          stationarySum (graph (square a S)) D = (n:ℂ) * (prediction n S.card : ℂ)

def SumBound : Prop :=
  ∀ n : ℕ, 0 < n → ∀ q : ℕ, Odd q → ∀ a : Fin n ≃ Layer q, ∀ S : Finset (ZMod q),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → 4 * (S.card:ℝ) / n ≤ ε →
      ∀ B : Finset (Point n), Representatives (graph (square a S)) ε AllBlocks B →
        (B.card : ℝ) ≤ (1+16*ε)*n →
        ‖stationarySum (graph (square a S)) B - (n:ℂ) * (prediction n S.card : ℂ)‖ ≤ 16*ε*n

theorem of_steps (hl : LatinLaw) (hc : CharacterPack) (hs : CharacterPack → SumBound)
    (ht : LatinLaw → SumBound → FullFormula → FineSeparation → Approximation)
    (hm : LatinLaw → Approximation → HalfLower)
    (hf : FullFormula) (hd : FineSeparation) : HalfLower :=
  hm hl (ht hl (hs hc) hf hd)

end

end PerfectCovers.Binary
