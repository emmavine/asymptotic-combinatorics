module

public import SpectralFactors.Double.Neighbors

@[expose] public section

/-! Expansion after removing a bounded number of incidences at each vertex. -/

namespace SpectralFactors.Double

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {G H : Edges V} {U S : Finset V} {a b : ℝ}

lemma cut_le_union (G H : Edges V) (S : Finset V) :
    (cut G S).card ≤ (cut H S).card + (cut (G \ H) S).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro e he
  obtain ⟨hg,hc⟩ := mem_cut.mp he
  by_cases hh : e ∈ H
  · exact mem_union_left _ (mem_cut.mpr ⟨hh,hc⟩)
  exact mem_union_right _ (mem_cut.mpr ⟨mem_sdiff.mpr ⟨hg,hh⟩,hc⟩)

/-- The target may also acquire edges. Only the missing edges cost expansion. -/
lemma loss (hs : Simple H) (hu : Carried H U) (he : Expands G U a)
    (hl : ∀ x ∈ U, (deg (G \ H) x : ℝ) ≤ a - b) :
    Expands H U b := by
  apply (expands_small hs hu).mpr
  intro S hS hsmall
  have hh := he S hS
  rw [min_eq_left hsmall] at hh
  have h₁ := cut_le_union G H S
  have h₂ : (cut G S).card ≤ (cut H S).card + ∑ x ∈ S, deg (G \ H) x :=
    h₁.trans (Nat.add_le_add_left (deg_le_cut_sum _ _) _)
  have hc : ((cut G S).card : ℝ) ≤ (cut H S).card + ∑ x ∈ S, (deg (G \ H) x : ℝ) :=
    by exact_mod_cast h₂
  have hm := sum_le_sum (s:=S) (fun x hx => hl x (hS hx))
  rw [sum_const,nsmul_eq_mul] at hm
  linarith only [hh,hc,hm]

lemma loss_sub (hs : Simple G) (hu : Carried G U) (he : Expands G U a)
    (hh : H ⊆ G) (hl : ∀ x ∈ U, (deg G x : ℝ) - deg H x ≤ a - b) :
    Expands H U b := by
  apply loss (hs.sub hh) (hu.sub hh) he
  intro x hx
  have h : (deg (G \ H) x : ℝ) + deg H x = deg G x := by exact_mod_cast deg_sdiff hh x
  linarith only [h,hl x hx]

lemma copies_loss [Fintype V] (hs : Simple G) (hu : Carried G U)
    (he : Expands (copies G) (tube U) a)
    (hh : H ⊆ G) (hl : ∀ x ∈ U, (deg G x : ℝ) - deg H x ≤ a - b) :
    Expands (copies H) (tube U) b := by
  apply loss_sub (simple hs) (carried hs hu) he (copies_mono hh)
  intro x hx
  rw [degree hs,degree (hs.sub hh)]
  exact hl _ (mem_tube.mp hx)
end

end SpectralFactors.Double
