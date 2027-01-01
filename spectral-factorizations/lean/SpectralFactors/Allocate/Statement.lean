module

public import SpectralFactors.Reopen.Statement
public import SpectralFactors.Reserve.Final

@[expose] public section

/-! Disjoint perfect matchings on the reopened sets. -/

namespace SpectralFactors.Allocate

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double Bisect Reopen

variable {V : Type} {D : ℕ}

structure Setup (d D s : ℕ) (p a ε t Q h δ η L : ℝ) : Prop where
  palette : D ≤ d
  degree : s ≤ d
  probability : 0 ≤ p
  admissible : t*(4*p^2*d) ≤ 1
  thin : Reserve.Draw d t (p*a/128) Q δ
  mean : Q = t*(p*s)
  budget : t*(2*ε)+δ ≤ η
  expansion : h ≤ t*(p*a/128)/2
  bisect : Rules d L Q h η (1/2)
  slack : 1 + η ≤ h/256

structure MatchingFamily (R : Edges V) (T : Fin D → Finset V)
    (F : Fin D → Edges V) : Prop where
  inside : ∀ i, F i ⊆ induced R (T i)
  one : ∀ i, ∀ x ∈ T i, deg (F i) x = 1
  disjoint : ∀ i j, i ≠ j → Disjoint (F i) (F j)

def DisjointMatchings : Prop :=
  ∀ {V : Type} [Fintype V] {R : Edges V} {d D s : ℕ} {p a ε t Q h δ η L : ℝ}
    {P J : Fin D → Edges V} {T : Fin D → Finset V},
    Setup d D s p a ε t Q h δ η L → Simple R → Regular R s →
    Holes R P J T d s a ε p → ∃ F, MatchingFamily R T F
end

end SpectralFactors.Allocate
