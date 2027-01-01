module

public import SpectralFactors.Reopen.Joint
public import SpectralFactors.Reopen.Overlap

@[expose] public section

/-! Closing the simultaneous reopening argument. -/

namespace SpectralFactors.Reopen

open Finset Real
open scoped Classical

noncomputable section

open Double

theorem reopening : Reopening := assemble cores extend keepStep overlap

theorem shorten {V : Type} [Fintype V] {G R : Edges V} {d D s : ℕ}
    {L a ε p b : ℝ} {P : Fin D → Edges V}
    (r : Setup d D s L a ε p b) (hs : Simple G) (hr : R ⊆ G) (hreg : Regular R s)
    (hx : Expands (copies R) univ a) (hev : Even (Fintype.card V))
    (hg : Nibble.Good G (G \ R) b P) :
    ∃ J T, Holes R P J T d s a ε p :=
  reopening r hs hr hreg hx hev hg
end

end SpectralFactors.Reopen
