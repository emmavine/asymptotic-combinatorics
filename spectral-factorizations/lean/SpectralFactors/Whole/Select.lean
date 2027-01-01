module

public import SpectralFactors.Whole.Little

@[expose] public section

/-! A single matrix meeting all requirements, before assigning the edges. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}

/-- A fixed matrix of ordinary bits meeting all requirements. -/
structure MatrixOK (B : I → V → Bool) : Prop where
  rows : Fintype.card I = Scale.rows R
  good : ∀ i, f.Good (B i)
  pairs : ∀ i j, i ≠ j → f.Linked (B i) (B j)
  normal : f.Normalized B
  small : f.Compatible B

lemma MatrixOK.le (h : f.MatrixOK B) : Fintype.card I ≤ d :=
  h.rows.le.trans f.scale.rows_le

lemma MatrixOK.positive (h : f.MatrixOK B) : (0:ℝ) < Fintype.card I := by
  rw [h.rows]
  exact_mod_cast f.scale.rows_pos

theorem matrix [Nonempty V] (hi : Fintype.card I = Scale.rows R) :
    ∃ B : I → V → Bool, f.MatrixOK B := by
  obtain ⟨P,⟨T⟩⟩ := f.rows_exist I
  have hh := (((f.all_rows T hi).both (f.all_pairs T hi)).both
    (f.normalized T hi)).both (f.little_pairs T hi)
  obtain ⟨ω,_,⟨⟨⟨hr,hp⟩,hn⟩,hs⟩⟩ := hh.exists_pos (pay_rows f.scale)
  exact ⟨f.realized T ω,hi,hr,hp,hn,hs⟩

end Zero.Frame

end

end SpectralFactors
