module

public import Spectre.Main
public import Spectre.Heavy.Main
public import Spectre.Row.Main
public import Spectre.Light.Main
public import Spectre.Net.Main
public import Spectre.Rows.Main

/-!
# The theorems, without hypothesis
-/

@[expose] public section


namespace Spectre

/-- **The trilinear bound.** -/
theorem theoremTrilinear : TheoremTrilinear :=
  trilinear_of_steps Row.bernstein Light.lightStep Net.net Heavy.heavyBound Rows.transferStep

/-- **Unions of rows** (upper bound). -/
theorem theoremSections : TheoremSections := sections_of_trilinear theoremTrilinear

/-- The conjecture of Linial and Luria, deduced from the trilinear bound. -/
theorem theoremDiscrepancy' : Discrepancy.TheoremDiscrepancy := discrepancy_of_trilinear theoremTrilinear

end Spectre
