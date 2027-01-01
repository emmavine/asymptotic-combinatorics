module

public import SpectralFactors.Allocate.Matching
public import SpectralFactors.Allocate.Assignment

@[expose] public section

/-! Each shortened color class receives its own perfect matching on the holes. -/

namespace SpectralFactors.Allocate

open Finset Real
open scoped Classical

noncomputable section

open Reopen

theorem disjointMatchings : DisjointMatchings := assemble allocate matching

theorem supply {V : Type} [Fintype V] {R : Edges V} {d D s : ℕ}
    {p a ε t Q h δ η L : ℝ} {P J : Fin D → Edges V} {T : Fin D → Finset V}
    (b : Setup d D s p a ε t Q h δ η L) (hs : Simple R) (hr : Regular R s)
    (hh : Holes R P J T d s a ε p) : ∃ F, MatchingFamily R T F :=
  disjointMatchings b hs hr hh
end

end SpectralFactors.Allocate
