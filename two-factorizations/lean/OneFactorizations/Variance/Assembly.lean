module

public import OneFactorizations.Variance.Dense
public import OneFactorizations.Variance.Targets

@[expose] public section

/-!
# The input needed at dense degrees
-/

namespace OneFactorizations.Variance

open Finset Filter OneFactorizations
open scoped Classical Topology

noncomputable section

/-- What the expansion at dense degrees uses. -/
def DenseInput : Prop :=
  ∃ L : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, n ≤ j → j ≤ dg n →
    relVar n j ≤ C * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    |Real.log (zbar (2 * n) j) -
        (Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) +
          Emu (2 * n) j (Sequential.Ptaylor L n j))| ≤ C * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))

/-- The expansion at dense degrees, from that input. -/
def StepDense' : Prop :=
  InclusionExpansion → NormTailRegular → ZeroFree → DenseInput → DenseExpansion

end

end OneFactorizations.Variance
