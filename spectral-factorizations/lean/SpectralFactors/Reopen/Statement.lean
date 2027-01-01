module

public import SpectralFactors.Bisect.Final
public import SpectralFactors.Nibble.Statement

@[expose] public section

/-! Reopening the holes of a partial coloring while controlling local overlaps. -/

namespace SpectralFactors.Reopen

open Finset Real
open scoped Classical

noncomputable section

open Double Bisect

variable {V : Type} [Fintype V] {D : ℕ}

structure Setup (d D s : ℕ) (L a ε p b : ℝ) : Prop where
  palette : D ≤ d
  restriction : Rules d L s a ε p
  missing : b ≤ ε
  small : ε ≤ p*a/128
  ends : b ≤ p^2*d
  overlaps : 4*Budget.time d*d ≤ (p^2*d)^2

/-- Each shortened matching leaves an even set of holes. The reservoir
restricted to that set remains expansive, and its edges have bounded overlap. -/
structure Holes (R : Edges V) (P J : Fin D → Edges V) (T : Fin D → Finset V)
    (d s : ℕ) (a ε p : ℝ) : Prop where
  keep : ∀ i, J i ⊆ P i
  uncovered : ∀ i x, x ∈ T i ↔ deg (J i) x = 0
  even : ∀ i, Even (T i).card
  degrees : ∀ i, Close (induced R (T i)) (T i) (p*s) (2*ε)
  expansion : ∀ i, Expands (copies (induced R (T i))) (tube (T i)) (p*a/128)
  edge : ∀ e ∈ R, ((univ.filter fun i => e ⊆ T i).card : ℝ) ≤ 4*p^2*d
  vertex : ∀ x, ((univ.filter fun i => x ∈ T i).card : ℝ) ≤ 8*p*d

def Reopening : Prop :=
  ∀ {V : Type} [Fintype V] {G R : Edges V} {d D s : ℕ}
    {L a ε p b : ℝ} {P : Fin D → Edges V},
    Setup d D s L a ε p b → Simple G → R ⊆ G → Regular R s →
    Expands (copies R) univ a → Even (Fintype.card V) →
    Nibble.Good G (G \ R) b P → ∃ J T, Holes R P J T d s a ε p
end

end SpectralFactors.Reopen
