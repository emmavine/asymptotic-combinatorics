module

public import ArcMarginals.Toolbox.Defs.Circuits
public import ArcMarginals.Toolbox.Defs.Landmarks
public import ArcMarginals.Toolbox.Diffusion
public import ArcMarginals.Toolbox.DispersionSeq
public import ArcMarginals.Toolbox.EnergyLoss
public import ArcMarginals.Toolbox.Skeleton.Access
public import ArcMarginals.Toolbox.Walk

@[expose] public section

/-!
# Test weights for candidate configurations
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Skel

open Finset SimpleGraph ArcMarginals Toolbox Filter Topology
open Classical

section It

variable {ι : Type} [Fintype ι] {U : ι → ι → ℝ}

lemma it_sum {κ : Type} (T : Finset κ) (g : κ → ι → ℝ) (j : ℕ) (v : ι) :
    iterP U j (fun u => ∑ c ∈ T, g c u) v = ∑ c ∈ T, iterP U j (g c) v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    show ∑ u, U v u * iterP U j (fun u => ∑ c ∈ T, g c u) u = ∑ c ∈ T, ∑ u, U v u * iterP U j (g c) u
    rw [sum_comm]
    exact sum_congr rfl fun u _ => by rw [ih u, mul_sum]

lemma indS_nonneg (S : Finset ι) (v : ι) : 0 ≤ indS S v := by unfold indS; split_ifs <;> norm_num

end It

end Toolbox.Skel
