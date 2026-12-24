module

public import DenseHost.Templates.Step13Final
public import DenseHost.Norm.Lower
public import DenseHost.Norm.Upper

@[expose] public section

/-!
# The whole statement from part (ii) alone
-/

namespace DenseHost.Templates

/-- Part (i), from Sections 4b and 5 (both proved). -/
theorem partI : PartI :=
  partI_of_bounds (DenseHost.lowerHost section4b DenseHost.Blocks.section5)
    (DenseHost.upperHost section4b DenseHost.Blocks.section5)

/-- The theorem of the article is reduced to part (ii). -/
theorem mainStatement_of_partII (h2 : PartII) : MainStatement :=
  ⟨partI, h2, partIII_of_parts partI h2⟩

end DenseHost.Templates
