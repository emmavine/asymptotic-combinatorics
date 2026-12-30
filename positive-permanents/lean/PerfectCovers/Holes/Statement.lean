module

public import PerfectCovers.Statement

@[expose] public section

/-! Uniform bounds for prescribed missing points and prescribed cells in Latin squares. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- The Latin part of the bound for prescribed holes. -/
def LatinHoleBounds : Prop :=
  ∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, b+1 ≤ N ∧ ∀ n ≥ N, ∀ d ≤ b,
    ∀ L : Square n, IsLatin L → ∀ D : Fin 3 → Finset (Fin n), (∀ i, (D i).card = d) →
      (latinHoles L D (n-d) : ℝ) ≤ C*n*((n-d).factorial : ℝ)^2 / (n:ℝ)^(n-d)

/-- Perfect transversals containing every cell of a prescribed set. -/
def throughSet (L : Square n) (S : Finset (Cell n)) : ℕ :=
  ((transversals L n).filter fun T => S ⊆ T).card

def throughOne (L : Square n) (c : Cell n) : ℕ :=
  ((transversals L n).filter fun T => c ∈ T).card

def OneCell : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
    ∀ c : Cell n, (throughOne L c : ℝ) ≤ C / (n:ℝ) * n * latinFactor n n

/-- Uniform in the prescribed set, with the normalization for perfect transversals. -/
def PrescribedCells : Prop :=
  ∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, b+1 ≤ N ∧ ∀ n ≥ N,
    ∀ L : Square n, IsLatin L → ∀ S : Finset (Cell n), S.card ≤ b → Compatible L S →
      (throughSet L S : ℝ) ≤ C / (n:ℝ)^S.card * latinTop n

/-- A nonempty example with two prescribed compatible cells. -/
theorem prescribed_example :
    IsLatin cyclicThree ∧ Compatible cyclicThree {(0,0),(1,1)} ∧
      0 < throughSet cyclicThree {(0,0),(1,1)} := by
  refine ⟨cyclicThree_latin, cyclicThree_diagonal.2, card_pos.mpr ?_⟩
  refine ⟨{(0,0),(1,1),(2,2)}, mem_filter.mpr ⟨mem_transversals.mpr ?_, ?_⟩⟩
  · unfold IsPartialTransversal
    decide
  · decide

end

end PerfectCovers
