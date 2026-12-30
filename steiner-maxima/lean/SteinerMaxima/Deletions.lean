module

public import SteinerMaxima.Skeleton

@[expose] public section

/-! The two estimates required for the strict comparison. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings

/-- Bounds after deleting one model block or two arbitrary disjoint blocks. -/
def Deletions : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ (d p r : ℕ) (o : Bool), Family d p r n o →
    (∀ G : System n, Model d p r o G → ∀ B ∈ G,
      (n:ℝ) * mainTerm d n d (n/d-1) / 10 ≤ count G B (n/d-1)) ∧
    (∀ E : System n, IsDesign d E → ∀ H : Finset (Fin n), H.card = 2*d →
      (count E H (n/d-2) : ℝ) ≤ 1000000 * n * mainTerm d n (2*d) (n/d-2))

end

end SteinerMaxima
