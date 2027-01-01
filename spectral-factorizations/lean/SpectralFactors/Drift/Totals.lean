module

public import SpectralFactors.Drift.Local

@[expose] public section

/-! All one-row requirements and simultaneous realizations. -/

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

/-- Properties required one row at a time. -/
structure Good (b : V → Bool) : Prop where
  balance : Balanced f.A f.k b
  both : Reach.Both f.H f.b b R d
  accurate : f.Accurate b
  left : f.SizeControl f.X b
  right : f.SizeControl f.Y b

lemma Good.control (h : f.Good b) (hs : f.Side H) : f.SizeControl H b := by
  rcases hs with rfl|rfl
  · exact h.left
  · exact h.right

variable (T : Rows.Survey P I f.A (tile R) f.k f.p (slack R))

def realized (ω : P.Outcome) (i : I) (x : V) := T.bit i x ω

lemma good_row (i : I) :
    Guard P d (20+2*(d:ℝ)) (fun ω => f.Good (f.realized T ω i)) := by
  let L := Letters.row T f.margin i
  have he := Reach.both T f.scale f.interior f.simpleH (f.base.upper f.subH) f.initial.first i
  have hh := ((he.both (f.local_accurate L)).both
    (f.size_control L (H:=f.X) (.inl rfl))).both (f.size_control L (H:=f.Y) (.inr rfl))
  rw [show (8:ℝ)+12+d+d = 20+2*(d:ℝ) by ring] at hh
  exact hh.imp fun ω h => ⟨T.total i ω,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

lemma all_rows (hi : Fintype.card I = Scale.rows R) :
    Guard P d (d*(20+2*(d:ℝ))) (fun ω => ∀ i, f.Good (f.realized T ω i)) := by
  have hh := Guard.all univ (fun i ω => f.Good (f.realized T ω i)) (fun i _ => f.good_row T i)
  rw [card_univ,hi] at hh
  exact (hh.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr f.scale.rows_le)
    (by positivity))).imp fun _ h i => h i (mem_univ _)

end Zero.Frame

end

end SpectralFactors
