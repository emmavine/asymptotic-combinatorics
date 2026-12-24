module

public import DenseHost.Blocks.FieldMain

@[expose] public section

namespace DenseHost.Blocks

/-- Proposition 5.1 follows from the single remaining estimate `FieldRem`. -/
theorem section5_of_fieldRem (H : FieldRem) : DenseHost.Section5 :=
  section5_of_fieldNear (fieldNear_of_rem H)

end DenseHost.Blocks
