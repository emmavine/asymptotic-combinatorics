module

public import ArcMarginals.Toolbox.Basic.Cube

@[expose] public section

/-!
# Edges of the hypercube: counting lemmas
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Proofs

open Finset SimpleGraph ArcMarginals

variable {n : ℕ}

/-! ## Flips -/

lemma fl_apply (i k : Fin n) (x : V n) : fl i x k = if k = i then !x i else x k := by
  unfold fl ArcMarginals.flip
  rw [Function.update_apply]

lemma fl_same (i : Fin n) (x : V n) : fl i x i = !x i := by simp [fl_apply]

lemma fl_other {i k : Fin n} (h : k ≠ i) (x : V n) : fl i x k = x k := by simp [fl_apply, h]

lemma fl_fl (i : Fin n) (x : V n) : fl i (fl i x) = x := ArcMarginals.flip_flip i x

lemma fl_injective (i : Fin n) : Function.Injective (fl i : V n → V n) := fun x y h => by
  have := congrArg (fl i) h
  simpa only [fl_fl] using this

end Toolbox.Proofs
