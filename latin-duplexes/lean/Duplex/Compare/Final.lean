module

public import Duplex.Compare.Main

@[expose] public section

/-!
# Simple diagonals of laws on copies

The whole analytic part in one statement, without hypothesis: a law on copies of letters which satisfies `Signs.Inputs` has a diagonal of
positive weight with distinct cells. The constants `N₀`, `t`, `c` depend on the gap `g` only, then `δ` and the order.
-/

namespace Duplex
open Finset Duplex.Signs
open scoped BigOperators Classical

/-- **Simple diagonals.** -/
theorem simple_diagonal {g : ℝ} (hg : 0 < g) :
    ∃ N₀ : ℕ, ∃ t c : ℝ, 0 < N₀ ∧ 0 < t ∧ t ≤ g / 100 ∧ 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ,
      ∀ m ≥ m₀, ∀ J θ : ℝ, 1 ≤ J → J ^ N₀ ≤ m → 1 ≤ θ ^ N₀ * m → 0 < θ →
        ∀ (β : Type) [Fintype β] (C : Copies m β), Inputs g t c J θ δ C → C.HasSimple :=
  Signs.simple_diagonal comparison hg

end Duplex
