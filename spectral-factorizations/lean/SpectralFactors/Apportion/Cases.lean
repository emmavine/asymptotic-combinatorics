module

public import SpectralFactors.Apportion.Paired

@[expose] public section

/-! The internal assignment, uniform across all three size regimes. -/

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

lemma both_large (h : f.MatrixOK B) (hy : small R ≤ f.Y.card) :
    ∃ C, f.Assigned B C := by
  have hx := hy.trans (real_card f.sides_le)
  obtain ⟨q,hq⟩ := rounded f.scale h.rows hy
  obtain ⟨Q,hy',hc⟩ := f.large_side h (.inr rfl) hy hq
  obtain ⟨C,hx',he⟩ := f.large_side h (.inl rfl) hx (f.lift_quotas h.rows hq)
  refine ⟨_,f.join hx' hy' ?_⟩
  intro i
  rw [hc i,he i,addOffset]

theorem assign (h : f.MatrixOK B) : ∃ C, f.Assigned B C := by
  rcases le_or_gt (small R) (f.X.card:ℝ) with hx|hx
  · rcases le_or_gt (small R) (f.Y.card:ℝ) with hy|hy
    · exact f.both_large h hy
    · exact f.mixed_case h hx hy
  · exact f.paired h hx

end Zero.Frame

end

end SpectralFactors
