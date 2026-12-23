module

public import ArcMarginals.Realization.OneClassMain.Main
public import ArcMarginals.Realization.Families.Main

@[expose] public section

/-!
# The realization theorem, without any hypothesis

The statement is `Realization.RealizationTheorem` (`Statement.lean`).
-/

namespace Realization

/-- **The realization theorem.** For all exponents `a ∈ (0, 1)`, `B ≥ 1`, `D ≥ 1` there is a constant `C₀`
such that, for every threshold function `nn`, there are a rank `n₀` and a sequence `ε n → 0` with the
following property: every doubly stochastic matrix `W` admissible at a rank `n ≥ n₀` is realized by a
probability law on the Hamiltonian circuits of its support with exact arc marginals `W x y`, entropy at least
`matEntropy W - N - ε n * N` (`N` the number of vertices), energy of every circuit at most `C₀` times that
of `W` class by class, and pair probabilities at most `n^D * W x y * W x' y'`. -/
theorem realization : RealizationTheorem :=
  OneClassMain.realization_of_system Families.stepSystemAssembly

end Realization
