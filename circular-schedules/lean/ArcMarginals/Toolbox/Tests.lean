module

public import ArcMarginals.Toolbox.Defs.Tools
public import ArcMarginals.Toolbox.ConditionalLocalLemma

@[expose] public section

/-!
# Concentration, simultaneous tests, averages after dispersion
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Proofs

open Finset SimpleGraph ArcMarginals Filter Topology

/-! ## Concentration -/

lemma expect_sum (P : FinProd) {α : Type*} (s : Finset α) (f : α → P.Outcome → ℝ) :
    P.expect (fun ω => ∑ v ∈ s, f v ω) = ∑ v ∈ s, P.expect (f v) := by
  unfold FinProd.expect
  simp only [mul_sum]
  exact sum_comm

lemma expect_smul (P : FinProd) (c : ℝ) (f : P.Outcome → ℝ) :
    P.expect (fun ω => c * f ω) = c * P.expect f := by
  unfold FinProd.expect
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => by ring

end Toolbox.Proofs

namespace Toolbox

open Finset SimpleGraph ArcMarginals Filter Topology Proofs

end Toolbox
