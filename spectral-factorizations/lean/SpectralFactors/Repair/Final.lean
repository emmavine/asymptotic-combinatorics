module

public import SpectralFactors.Repair.Completion

@[expose] public section

/-! A covering estimate for all partial colorings on the fixed complement. -/

namespace SpectralFactors.Repair

open Finset Real
open scoped Classical

noncomputable section

theorem comparison : Comparison := assemble completion encoding
end

end SpectralFactors.Repair
