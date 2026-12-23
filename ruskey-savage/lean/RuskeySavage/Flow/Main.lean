module

public import RuskeySavage.Flow.FromIngredients
public import RuskeySavage.Flow.ScatteredVertices
public import RuskeySavage.Flow.RepresentativesMain
public import RuskeySavage.Flow.CutTests
public import RuskeySavage.Tools.Rounding

@[expose] public section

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
