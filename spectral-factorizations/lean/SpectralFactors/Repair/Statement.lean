module

public import SpectralFactors.Allocate.Final
public import SpectralFactors.Reopen.Final
public import SpectralFactors.Hamming.Final

@[expose] public section

/-! Completion of reopened matchings and the number of antecedents. -/

namespace SpectralFactors.Repair

open Finset Real
open scoped Classical

noncomputable section

open Double

variable {V : Type} [Fintype V] {d D s : ℕ}

/-- Matching requirements on a fixed reserve and on the constants. -/
structure Setup (d D s : ℕ) (b a p ε L t Q h δ η M r : ℝ) : Prop where
  split : D+s = d
  reopen : Reopen.Setup d D s L a ε p b
  allocate : Allocate.Setup d D s p a ε t Q h δ η M
  residual : 8*p*d ≤ a-r

/-- Only existence, at a single smaller degree, is needed. -/
def Finish (V : Type) [Fintype V] (s : ℕ) (r : ℝ) : Prop :=
  ∀ H : Edges V, Simple H → Regular H s → Expands H univ r →
    ∃ F, Factorization H s F

def Comparison : Prop :=
  ∀ {V : Type} [Fintype V] {G R : Edges V} {d D s : ℕ}
    {b a p ε L t Q h δ η M r : ℝ},
    Setup d D s b a p ε L t Q h δ η M r → Simple G → Regular G d →
    R ⊆ G → Regular R s → Expands (copies R) univ a →
    Even (Fintype.card V) → Finish V s r →
    (Nibble.count G (G \ R) D b : ℝ) ≤ col G d *
      exp ((Fintype.card V : ℝ)*d/2 * (1/((d:ℝ)+1) + 16*p*log ((d:ℝ)+1)))
end

end SpectralFactors.Repair
