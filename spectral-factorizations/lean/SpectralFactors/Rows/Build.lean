module

public import SpectralFactors.Rows.Marginals

@[expose] public section

/-! Independent rows with exact sizes and local probability estimates. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack

namespace Rows

variable {V I : Type} [Fintype V] [Fintype I] {A S T : Finset V} {B k : ℕ}
variable {p : V → ℝ} {η : ℝ} {x y : V} {P : FinProd}

namespace Local

variable {L : Tiles.Layout A B}

def survey (I : Type) [Fintype I] (Q : L.Quota (target A p) k)
    (h : Margin p η) (hB : 8 ≤ η^3*B) :
    Survey (space I L (target_margin A h)) I A B k p η where
  key i x := (i,L.key x)
  bit i x ω := flip A x (bits Q (target_margin A h) i x ω)
  dep i x := by
    intro ω ω' he
    dsimp only
    rw [local_dep Q (target_margin A h) i x ω ω' he]
  line _ _ _ _ he := congrArg Prod.fst he
  width i c := by
    refine (card_le_card ?_).trans (L.bounds c.2).2
    intro x hx
    simp only [mem_filter] at hx
    exact L.key_eq.mp (congrArg Prod.snd hx.2)
  separate _ _ _ hx hy he := L.different hx hy (congrArg Prod.snd he)
  single i x b := by
    simp_rw [flip_eq]
    simpa only [target_prob] using one Q (target_margin A h) hB i x (flip A x b)
  pair i x y b c hn := by
    simp_rw [flip_eq]
    simpa only [target_prob] using
      two Q (target_margin A h) hB i x y (flip A x b) (flip A y c) hn
  total i ω := by
    simp only [effective,twice]
    exact total Q (target_margin A h) i ω

end Local

theorem build (I : Type) [Fintype I] (hA : B ≤ A.card) (hC : B ≤ (univ \ A).card)
    (h : Margin p η) (hB : 8 ≤ η^3*B) (ht : ∑ x, target A p x = (k:ℝ)) :
    ∃ P : FinProd, Nonempty (Survey P I A B k p η) := by
  have hb : 0 < B := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at hB
    norm_num at hB
  obtain ⟨L⟩ := Tiles.layout hb hA hC
  have hm := target_margin A h
  have h₁ : 1 ≤ η*B := by
    have hh := pow_le_of_le_one h.pos.le h.small (show 3 ≠ (0:ℕ) by decide)
    linarith only [hB,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg B : (0:ℝ) ≤ B)]
  obtain ⟨Q⟩ := L.quota (target A p) h₁ h.pos.le
    (fun x => ⟨h.pos.le.trans (hm.bound x).1,(hm.bound x).2⟩) ht
  exact ⟨_,⟨Local.survey I Q h hB⟩⟩

end Rows

end

end SpectralFactors
