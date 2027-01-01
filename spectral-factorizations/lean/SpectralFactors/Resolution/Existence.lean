module

public import SpectralFactors.Resolution.Applied

@[expose] public section

/-! Existence under the combinatorial expansion condition. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse Dealer 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable {C Q : I → Edges V} {q : I → ℕ}
variable [Nonempty V]

include f in
theorem factor : ∃ T, Factorization G d T := by
  let I := Fin (Scale.rows R)
  have hi : Fintype.card I = Scale.rows R := Fintype.card_fin _
  exact Bipartite.exists_factorization f.simple (f.plan.sum hi)
    f.all_parts (f.obtainable hi)

theorem frame (z : Large R d) (he : Even (Fintype.card V)) (hg : Simple G) (hr : Regular G d)
    (hx : Expands G univ (Scale.unit R*d/2)) : Nonempty (Frame G R d) := by
  obtain ⟨A,k,a,f⟩ := Core.setup z hg hr he hx
  exact SpectralFactors.Zero.construct f

theorem finite_existence (z : Large R d) (he : Even (Fintype.card V))
    (hg : Simple G) (hr : Regular G d) (hx : Expands G univ (Scale.unit R*d/2)) :
    ∃ T, Factorization G d T := by
  obtain ⟨f⟩ := frame z he hg hr hx
  exact f.factor

end Zero.Frame

end

end SpectralFactors
