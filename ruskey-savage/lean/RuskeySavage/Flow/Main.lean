import RuskeySavage.Flow.FromIngredients
import RuskeySavage.Flow.ScatteredVertices
import RuskeySavage.Flow.RepresentativesMain
import RuskeySavage.Flow.CutTests
import RuskeySavage.Tools.Rounding

/-!
# The flow theorem

`Combined.Flow.stepFlow` proves the hypothesis `Combined.StepFlow` of the chain, from
* the lemma on the neighbors of dispersed centers `toolStars`, the cut criterion `toolFlow`, the lemma on scattered
  vertices `toolSparse`,
* the representatives lemma `stepNets`, the lemma on the cut tests `stepCutTests`.
-/

namespace Combined.Flow

/-- **The flow theorem.** -/
theorem stepFlow : Combined.StepFlow := stepFlow_of stepNets stepCutTests toolSparse

end Combined.Flow
