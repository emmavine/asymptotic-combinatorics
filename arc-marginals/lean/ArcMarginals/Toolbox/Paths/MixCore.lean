module

public import ArcMarginals.Toolbox.Skeleton.Candidates

@[expose] public section

/-!
# Mixing of a bistochastic walk, in abstract form
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Mix

open Finset Toolbox Toolbox.Skel
open Classical

variable {ι : Type} [Fintype ι]

/-! ## Powers as matrices -/

lemma iterP_mulVec (A : ι → ι → ℝ) (j : ℕ) (f : ι → ℝ) :
    iterP A j f = (Matrix.of A ^ j).mulVec f := by
  induction j with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    rfl

lemma powM_eq (A : ι → ι → ℝ) (j : ℕ) (x y : ι) : powM A j x y = (Matrix.of A ^ j) x y := by
  unfold powM
  rw [iterP_mulVec]
  have h : indS {y} = Pi.single y (1 : ℝ) := by
    funext z; unfold indS; simp only [mem_singleton, Pi.single_apply]
  rw [h, Matrix.mulVec_single_one]; rfl

/-- Reversal of the walk. -/
lemma powM_rev (A : ι → ι → ℝ) (j : ℕ) (x y : ι) :
    powM (fun x y => A y x) j x y = powM A j y x := by
  rw [powM_eq, powM_eq]
  have h : (Matrix.of fun x y => A y x) = (Matrix.of A).transpose := rfl
  rw [h, ← Matrix.transpose_pow]; rfl

end Toolbox.Mix
