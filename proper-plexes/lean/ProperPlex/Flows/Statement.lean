module

public import ProperPlex.Statement

@[expose] public section

namespace ProperPlex

open Finset

/-- All four permitted nonzero integer weights. -/
abbrev FlowValue := ↥({-2, -1, 1, 2} : Finset ℤ)

/-- The sum is taken once over every block containing the given point. -/
def IsFlow {n : ℕ} (B : System n) (f : B → FlowValue) : Prop :=
  ∀ v : Fin n, (∑ e : B with v ∈ e.val, (f e).val) = 0

instance {n : ℕ} (B : System n) : DecidablePred (IsFlow B) := fun f => by
  unfold IsFlow
  infer_instance

def flowCount {n : ℕ} (B : System n) : ℕ :=
  (univ.filter (IsFlow B)).card

/-- Existence and the entropy per block, uniformly over all triple systems. -/
def ZeroSumFlows : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 37 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ B : System n, IsSteiner B →
    (∃ f, IsFlow B f) ∧
    Real.exp ((Real.log 4 - ε) * B.card) ≤ (flowCount B : ℝ) ∧ flowCount B ≤ 4 ^ B.card

end ProperPlex
