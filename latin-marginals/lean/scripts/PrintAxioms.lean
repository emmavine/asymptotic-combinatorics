module

public import Marginals

/-!
Run by `check.sh` after the build (`lake env lean scripts/PrintAxioms.lean`). The list of axioms does not depend on
this command only: `ScanConstants.lean` finds them by reading the compiled files.
This file is not part of a library.
-/

/-! The statements are theorems. -/

example : Marginals.Full.MainTheorem := Marginals.Full.mainTheorem

example : Marginals.Full.PowerTheorem := Marginals.Full.powerTheorem

example : Marginals.Full.BoundedTheorem := Marginals.Full.boundedTheorem

example : Marginals.Factor.FactorMainTheorem := Marginals.Factor.factorMainTheorem

/-! Axioms. -/

#print axioms Marginals.Full.mainTheorem
#print axioms Marginals.Full.latin_marginals_interior
#print axioms Marginals.Full.powerTheorem
#print axioms Marginals.Full.boundedTheorem
#print axioms Marginals.Factor.factorMainTheorem
#print axioms Marginals.Factor.factorization_marginals_interior
#print axioms Marginals.latin_marginals
#print axioms Marginals.latin_marginals_radius
#print axioms Marginals.factorization_marginals
#print axioms Marginals.factorization_marginals_radius

/-! Checks of the definitions and of the hypotheses. -/

#print axioms Marginals.IsLatin.symbol
#print axioms Marginals.IsProper.perfect
#print axioms Marginals.latin_necessary
#print axioms Marginals.factorization_necessary
#print axioms Marginals.Full.hypotheses_consistent
#print axioms Marginals.Full.hypotheses_consistent_large
#print axioms Marginals.Factor.hypotheses_consistent
#print axioms Marginals.Factor.hypotheses_consistent_large
#print axioms Marginals.Factor.card_four
