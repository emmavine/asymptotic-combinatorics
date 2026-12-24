module

public import RS.Prob
public import RS.Cor12Aux

/-!
# Projections onto fibres of the cube
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace RuskeySavage
namespace WP9

open Finset SimpleGraph

section Fibers

variable {n : ℕ} {D : Finset (Fin n)}

lemma proj_idx (D : Finset (Fin n)) (v : V n) : IsIndex D (proj D v) := by
  intro i hi; simp [proj, hi]

lemma proj_flip_mem {i : Fin n} (hi : i ∈ D) (v : V n) : proj D (flip i v) = proj D v := by
  funext j; unfold proj; split_ifs with hj
  · rfl
  · rw [flip_apply_ne (show j ≠ i from fun h => hj (h ▸ hi))]

end Fibers

end WP9
end RuskeySavage

namespace RuskeySavage
namespace WP9

open Finset SimpleGraph

end WP9
end RuskeySavage

namespace RuskeySavage
namespace WP9

open Finset SimpleGraph

end WP9
end RuskeySavage

namespace RuskeySavage
namespace WP9

open Finset SimpleGraph

end WP9
end RuskeySavage

namespace RuskeySavage

open Finset SimpleGraph WP9

end RuskeySavage

namespace RuskeySavage
namespace WP9

open Finset SimpleGraph

end WP9

end RuskeySavage
