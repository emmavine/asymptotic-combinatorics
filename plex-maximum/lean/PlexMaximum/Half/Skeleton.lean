module

public import PlexMaximum.Recovery.Scale
public import PlexMaximum.Rigidity.Statement
public import PerfectCovers.Half.Conclusion

@[expose] public section

/-! The powered counterpart of PerfectCovers.Half.Skeleton.
The labels and the sets of high directions are independent of the index. -/

namespace PlexMaximum.Half

open NearTransversals Finset
open scoped Classical
open PerfectCovers PerfectCovers.Half PerfectCovers.Rigidity
open NearTransversals.Geometry
open PlexMaximum.Rigidity

noncomputable section

variable {n : ℕ} {L : Square n} {u : Point n}
  {G : Type} [AddCommGroup G] [Fintype G]

variable {r : ℕ}

/-- Only the image of the dual group remains after the truncation. -/
structure Data (r : ℕ) (L : Square n) (d : ℝ) (C : ℕ) (a : Coord n → G)
    (p : AddChar G ℂ → Point n) : Prop where
  size : Fintype.card G ≤ n+C
  small : (Fintype.card G:ℝ) ≤ (1+d)*n
  support : ∀ i, n ≤ (univ.image (fun x => a (i,x))).card + C
  bad : (badCells L a).card ≤ C*n
  peaks : ∀ χ, Peak (graph L) (1/4) (p χ)
  close : ∀ χ, Rays C (scaled (p χ)) (frequency a χ)
  mass : (1/2+13*d)*n ≤ (∑ χ, (weight L (p χ))^r).re

def Gather (r : ℕ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1/100 → ∃ C N : ℕ, 1 ≤ C ∧ 1 ≤ N ∧
    ∀ n ≥ N, ∀ L : Square n, IsLatin L →
      (1/2+16*d)*top n r ≤ (LatinPlexes.full L r:ℝ) →
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : Coord n → G)
        (p : AddChar G ℂ → Point n), Data r L d C a p

def Transfer (r : ℕ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1/100 → ∀ C : ℕ, 1 ≤ C →
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ (L : Square n) (G : Type) [AddCommGroup G] [Fintype G] (a : Coord n → G)
        (p : AddChar G ℂ → Point n), IsLatin L → Data r L d C a p →
      ∃ A : Square n, PlexMaximum.Admissible r A ∧ (editDistance L A:ℝ) ≤ D*n

theorem of_transfer (hr : 1 ≤ r) (h : Gather r) (g : Transfer r) : PlexMaximum.HalfStability r := by
  intro δ hd
  let d := min (δ/16) (1/100)
  have he : 0 < d := by unfold d; positivity
  have hs : d ≤ 1/100 := min_le_right _ _
  obtain ⟨C,N,hC,hN,hc⟩ := h d he hs
  obtain ⟨D,hD,M,hM,hg⟩ := g d he hs C hC
  refine ⟨D,hD,max N M,by omega,?_⟩
  intro m hm T hT hv
  have hp := PlexMaximum.top_pos (n := m) (by omega) hr
  have ht : 1/2+16*d ≤ 1/2+δ := by linarith [show d ≤ δ/16 from min_le_left _ _]
  obtain ⟨H,ha,hf,b,q,hb⟩ := hc m (by omega) T hT
    ((mul_le_mul_of_nonneg_right ht hp.le).trans hv)
  exact hg m (by omega) T H b q hT hb

end

end PlexMaximum.Half
