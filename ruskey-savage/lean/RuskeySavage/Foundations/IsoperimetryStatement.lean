module

public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.Hypercube

@[expose] public section

/-!
# Statement of the edge isoperimetric inequality
-/

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

/-- **Edge isoperimetric inequality** (statement): at least `|S| (n - log₂ |S|)` edges leave a set `S` of vertices of
`Q_n`. Proved in `Foundations/EdgeIsoperimetry.lean`. -/
def EdgeIso : Prop :=
  ∀ n : ℕ, ∀ S : Finset (V n),
    (S.card : ℝ) * (n - Real.logb 2 S.card) ≤
      ((univ.filter (fun p : V n × V n => p.1 ∈ S ∧ p.2 ∉ S ∧ (Q n).Adj p.1 p.2)).card : ℝ)

end RuskeySavage
