module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Conclusion
public import BlockLaws.Comparison.Conclusion
public import BlockLaws.Comparison.Lattice.Conclusion
public import BlockLaws.Model.Latin

@[expose] public section

namespace BlockLaws

open Finset

variable {n D i j k : ℕ}

noncomputable section


/-- The uniform relative local estimate, central attainability and the tail bound. -/
theorem local_law : LocalLaw := Resolution.localLaw

/-- All events of the complete table, in common lattice coordinates. -/
theorem universality : UniversalLaw := Comparison.universal_of_local local_law

/-- The Latin square theorem with exponent 1/8. -/
theorem latin_universality : LatinUniversality := latin_of_universal universality

/-- The overlap estimate in two different coordinate systems. -/
theorem lattice_overlap : Comparison.Lattice.LatticeOverlap :=
  Comparison.Lattice.overlap_of_local local_law

end
end BlockLaws
