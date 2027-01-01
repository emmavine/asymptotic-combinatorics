module

public import SpectralFactors.Reserve.Adjust
public import SpectralFactors.Reserve.Sampling

@[expose] public section

/-! The reserve is chosen once, before sampling partial colorings. -/

namespace SpectralFactors.Reserve

open Finset Real
open scoped Classical

noncomputable section

open Double

theorem regularReserve : RegularReserve := assemble coins sampling adjust

theorem select {V : Type} [Fintype V] {G : Edges V}
    {d s : ℕ} {u θ L Q a ε z : ℝ} (h : Setup d s u θ L Q a ε z)
    (hs : Simple G) (hr : Regular G d) (hev : Even (Fintype.card V))
    (he : Expands G univ (u*d/2)) (hn : ¬ Near G u) :
    ∃ R ⊆ G, Regular R s ∧ Expands (copies R) univ (a/2) :=
  regularReserve h hs hr hev he hn
end

end SpectralFactors.Reserve
