module

public import PerfectCovers.Rigidity.Allocation
public import PerfectCovers.Rigidity.Correction
public import PerfectCovers.Rigidity.Extraction
public import PerfectCovers.Rigidity.Reconstruction

@[expose] public section

/-! Rigidity above one half for the finite law of defects of a Latin square. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

open Rigidity

/-- At the explicit finite thresholds the original group has order exactly n.
Subtracting the modes of the exceptional factors makes every part bijective. -/
theorem recovered_labels {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    {L : Square n} {a : Coord n → G} {E : Finset (Coord n)} {δ : ℝ} (d : Data L a E C δ) :
    Fintype.card G = n ∧ (∑ g : G, g) = 0 ∧
      ∃ μ, Majorities L a E δ μ ∧ ∀ i, Function.Bijective (part (a-μ) i) := by
  obtain ⟨μ,u⟩ := extraction d
  have r := correction d u
  have hQ : Fintype.card G ≤ n := by
    by_contra! h
    linarith [no_excess d u r h,d.high,d.pos]
  have hc : Fintype.card G = n :=
    (Fintype.card_congr (r.equiv hQ 0)).symm.trans (Fintype.card_fin _)
  have hs : ∑ g : G, g = 0 :=
    ((r.equiv hQ 0).sum_comp id).symm.trans (label_balance u r hQ)
  exact ⟨hc,hs,μ,u,r.bij hQ⟩

/-- A distinguished atom strictly above half forces a linear edit bound to
an admissible abelian table. The local density may be fixed independently
of every bound in the input. -/
theorem defect_rigidity : DefectRigidity :=
  of_steps extraction correction no_excess reconstruction

end

end PerfectCovers
