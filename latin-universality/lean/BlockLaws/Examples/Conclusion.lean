module

public import BlockLaws.Examples.Incidence
public import BlockLaws.Examples.Orthogonal
public import BlockLaws.Examples.Array
public import BlockLaws.Examples.Steiner
public import BlockLaws.Examples.Factorization
public import BlockLaws.Examples.Hypercube

/-!
# Total variation for synchronized Latin squares

The single-mark theorem encoded_of_universal also applies to the encodings
of orthogonal arrays, Steiner triples, one-factorizations and plane sections.
-/

@[expose] public section

namespace BlockLaws.Examples

/-- The constants depend only on the family size and private fraction. -/
theorem family_of_universal (hU : UniversalLaw) : FamilyLaw :=
  family_of_inputs hU family_input

/-- Pairwise orthogonality leaves only the family size as a parameter. -/
theorem mols_of_universal (hU : UniversalLaw) : MolsLaw :=
  mols_of_inputs (family_of_universal hU) (fun hn hS => hS.private_half hn) MOLS.agreement_eq

end BlockLaws.Examples
