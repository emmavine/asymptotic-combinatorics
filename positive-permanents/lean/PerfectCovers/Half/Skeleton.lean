module

public import PerfectCovers.Half.Statement
public import PerfectCovers.Groups.Comparison

@[expose] public section

/-! How the four finite inputs imply uniform stability with a fixed gap. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Rigidity

namespace Half

variable {n : ℕ} {L : Square n} {u : Point n}
  {G : Type} [AddCommGroup G] [Fintype G]

/-- Only the image of the dual group remains after the truncation. -/
structure Data (L : Square n) (d : ℝ) (C : ℕ) (a : Coord n → G)
    (p : AddChar G ℂ → Point n) : Prop where
  size : Fintype.card G ≤ n+C
  small : (Fintype.card G:ℝ) ≤ (1+d)*n
  support : ∀ i, n ≤ (univ.image (fun x => a (i,x))).card + C
  bad : (badCells L a).card ≤ C*n
  peaks : ∀ χ, Peak (graph L) (1/4) (p χ)
  close : ∀ χ, Rays C (scaled (p χ)) (frequency a χ)
  mass : (1/2+13*d)*n ≤ (∑ χ, weight L (p χ)).re

def Gather : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1/100 → ∃ C N : ℕ, 1 ≤ C ∧ 1 ≤ N ∧
    ∀ n ≥ N, ∀ L : Square n, IsLatin L →
      (1/2+16*d)*latinTop n ≤ (count L n:ℝ) →
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : Coord n → G)
        (p : AddChar G ℂ → Point n), Data L d C a p

def Transfer : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1/100 → ∀ C : ℕ, 1 ≤ C →
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ (L : Square n) (G : Type) [AddCommGroup G] [Fintype G] (a : Coord n → G)
        (p : AddChar G ℂ → Point n), IsLatin L → Data L d C a p →
      ∃ A : Square n, Admissible A ∧ (editDistance L A:ℝ) ≤ D*n

theorem of_transfer (h : Gather) (g : Transfer) : HalfStability := by
  intro δ hd
  let d := min (δ/16) (1/100)
  have he : 0 < d := by unfold d; positivity
  have hs : d ≤ 1/100 := min_le_right _ _
  obtain ⟨C,N,hC,hN,hc⟩ := h d he hs
  obtain ⟨D,hD,M,hM,hg⟩ := g d he hs C hC
  refine ⟨D,hD,max N M,by omega,?_⟩
  intro m hm T hT hv
  have hp := Groups.top_pos (n := m) (by omega)
  have ht : 1/2+16*d ≤ 1/2+δ := by linarith [show d ≤ δ/16 from min_le_left _ _]
  obtain ⟨H,ha,hf,b,q,hb⟩ := hc m (by omega) T hT
    ((mul_le_mul_of_nonneg_right ht hp.le).trans hv)
  exact hg m (by omega) T H b q hT hb

theorem of_inputs (g : FullFormula → FineSeparation → Rounding → Reconstruction → Gather)
    (t : LocalLaw → DefectRigidity → Transfer) (hf : FullFormula) (hs : FineSeparation)
    (hr : Rounding) (hb : Reconstruction) (hl : LocalLaw) (hd : DefectRigidity) :
    HalfStability := of_transfer (g hf hs hr hb) (t hl hd)

end Half

end

end PerfectCovers
