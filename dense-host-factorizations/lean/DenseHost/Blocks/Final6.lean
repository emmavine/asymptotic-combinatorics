module

public import DenseHost.Blocks.Final5
public import DenseHost.Blocks.PermMain

@[expose] public section

/-! # `Section5` from `FieldNear` alone -/

namespace DenseHost.Blocks

theorem section5_of_fieldNear (h : FieldNear) : DenseHost.Section5 := section5_of_stepPerm (stepPerm_of_field h)

end DenseHost.Blocks
