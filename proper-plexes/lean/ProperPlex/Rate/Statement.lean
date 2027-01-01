module

public import ProperPlex.Statement

@[expose] public section

namespace ProperPlex.Rate
open Finset

noncomputable section

/-- Two explicit exponential bounds. The second size parameter is the cell count. -/
def Bounds (C : ℝ) (n N : ℕ) (H : ℝ) (count : ℕ) : Prop :=
  Real.exp (H * N - C * (n : ℝ)^2 / (Real.log n)^3) ≤ (count : ℝ) ∧
  (count : ℝ) ≤ Real.exp (H * N)

section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : E → Finset V)
    {m : ℕ}

def Ordered [DecidableEq E] (C : ℝ) (n ρ : ℕ) (k : Fin m → ℕ) : Prop :=
  Bounds C n (Fintype.card E) (entropy ρ k) (partitionCount A k)

def Single (C : ℝ) (n ρ k : ℕ) : Prop :=
  Bounds C n (Fintype.card E) (binaryEntropy ρ k) (plexCount A k)

end

/-- Quantitative form of the ordered count, uniform in the object and the sizes. -/
def OrderedRate : Prop :=
  ∀ α : ℝ, 0 < α → ∀ m : ℕ, 2 ≤ m →
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        PartSizes α n (latinOK n) k → Ordered (latin L) C n n k) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        PartSizes α ((n - 1) / 2) (steinerOK n) k →
          Ordered (steiner B) C n ((n - 1) / 2) k)

/-- The corresponding error for dense individual plexes. -/
def DenseRate : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : ℕ,
        Dense α n k → latinOK n k → Single (latin L) C n n k) ∧
      (∀ B : System n, IsSteiner B → ∀ k : ℕ,
        Dense α ((n - 1) / 2) k → steinerOK n k →
          Single (steiner B) C n ((n - 1) / 2) k)

end

end ProperPlex.Rate
