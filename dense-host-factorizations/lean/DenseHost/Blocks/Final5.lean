module

public import DenseHost.Blocks.Reduced
public import DenseHost.Blocks.OneMain
public import DenseHost.Blocks.TypFinal

@[expose] public section

/-! # `Section5` from `StepPerm` alone -/

namespace DenseHost.Blocks

theorem section5_of_stepPerm (h : StepPerm) : DenseHost.Section5 := section5_of_gauss stepOne h stepTyp

end DenseHost.Blocks
