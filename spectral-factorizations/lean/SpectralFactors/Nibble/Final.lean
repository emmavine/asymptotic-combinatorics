module

public import SpectralFactors.Nibble.Palette
public import SpectralFactors.Nibble.Parameters

@[expose] public section

/-! Lower bound for partial colorings in regular graphs. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

/-- Many proper partial colorings simultaneously have small defects
in each row and in each color on every ambient neighborhood. -/
theorem lowerBound : LowerBound := assemble parameters finiteBound

end

end SpectralFactors.Nibble
