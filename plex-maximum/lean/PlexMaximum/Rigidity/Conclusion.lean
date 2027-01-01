module

public import PlexMaximum.Rigidity.Pullback
public import PlexMaximum.Rigidity.Damping
public import PlexMaximum.Rigidity.Rebuild

@[expose] public section

/-! Reconstruction from a large atom of any positive convolution power. -/

namespace PlexMaximum.Rigidity

open Finset
open NearTransversals (Coord Square)
open PerfectCovers.Rigidity
open scoped Classical

noncomputable section

/-- At the explicit finite thresholds the original group has order exactly n
and satisfies the required divisibility condition for its total sum. -/
theorem recovered_labels {r n C : ℕ} (hr : 1 ≤ r)
    {G : Type} [AddCommGroup G] [Fintype G]
    {L : Square n} {a : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}
    (d : Bounds L a E C δ) (hp : 1/2+δ ≤ powerLaw r L a E) :
    Fintype.card G = n ∧ r • (∑ g : G, g) = 0 ∧
      ∃ μ, Profile L a E δ μ ∧ ∀ i, Function.Bijective (part (a-μ) i) := by
  obtain ⟨μ,u,hbal,hh⟩ := pullback hr d hp
  have t := correct_labels d u
  have hQ : Fintype.card G ≤ n := by
    by_contra! h
    linarith [bound_atoms d u t h (∑ v, μ v),d.pos]
  have hc : Fintype.card G = n :=
    (Fintype.card_congr (t.equiv hQ 0)).symm.trans (Fintype.card_fin _)
  have he : ∑ x, t.equiv hQ 0 x = ∑ g : G, g := (t.equiv hQ 0).sum_comp id
  have hs := scaled_label_balance hbal t hQ
  rw [he] at hs
  exact ⟨hc,hs,μ,u,t.bij hQ⟩

/-- Above half, the power law forces an admissible abelian table within linear edit distance. -/
theorem defect_rigidity {r : ℕ} (hr : 1 ≤ r) : PowerRigidity r :=
  assemble (pullback hr) correct_labels bound_atoms (rebuild r)

end

end PlexMaximum.Rigidity
