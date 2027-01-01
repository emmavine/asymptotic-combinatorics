module

public import BlockLaws.Examples.Statement

/-! # Reduction of the three comparisons to finite incidence identities -/

@[expose] public section

namespace BlockLaws.Examples

noncomputable section

variable {n D i j k : ℕ}

/-- The finite information needed to apply the general signed-array theorem. -/
structure FamilyInput (S : Family n D) (δ : ℝ) : Prop where
  bounded : Bounded (synchronized S) D
  lines : Lines (synchronized S) (fun _ => 1)
  generates : Generates (synchronized S) D δ
  gram_eq : gram (synchronized S) = agreement S
  law_eq : ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
    law (synchronized S) s t u = jointLaw S s t u

theorem family_of_inputs (hU : UniversalLaw)
    (h : ∀ {n D : ℕ} (S : Family n D) {δ : ℝ},
      0 < D → LatinFamily S → Private S δ → FamilyInput S δ) : FamilyLaw := by
  intro D hD δ hδ
  obtain ⟨C, hC, N, hN, hmain⟩ := hU D hD D δ (by exact_mod_cast hD) hδ
  refine ⟨C, hC, N, hN, ?_⟩
  intro n hn i j k s t u hs ht hu S T hS hT hpS hpT hag E
  have a := h S hD hS hpS
  have b := h T hD hT hpT
  have he := a.gram_eq.trans (hag.trans b.gram_eq.symm)
  rw [← a.law_eq s t u, ← b.law_eq s t u]
  exact hmain n hn s t u hs ht hu _ _ _ a.bounded a.lines a.generates
    b.bounded b.lines b.generates he E

/-- It is enough to get one half of the cells private for all sufficiently large n. -/
theorem mols_of_inputs (hF : FamilyLaw)
    (hp : ∀ {n D : ℕ} {S : Family n D}, 2 * D ≤ n → MOLS S → Private S (1 / 2))
    (ha : ∀ {n D : ℕ} {S T : Family n D}, MOLS S → MOLS T → agreement S = agreement T) :
    MolsLaw := by
  intro D hD
  obtain ⟨C, hC, N, hN, hmain⟩ := hF D hD (1 / 2) (by norm_num)
  refine ⟨C, hC, max N (2 * D), hN.trans (le_max_left _ _), ?_⟩
  intro n hn i j k s t u hs ht hu S T hS hT
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn
  exact hmain n h₁ s t u hs ht hu S T hS.latin hT.latin (hp h₂ hS) (hp h₂ hT) (ha hS hT)

/-- A single mark retains the full rate of the general signed-array result. -/
theorem encoded_of_universal (hU : UniversalLaw) : EncodedLaw := by
  obtain ⟨C, hC, N, hN, hmain⟩ := hU 1 zero_lt_one 1 1 le_rfl zero_lt_one
  refine ⟨C, hC, N, hN, ?_⟩
  intro n hn i j k s t u hs ht hu A B hA hB
  obtain ⟨L, hL, rfl⟩ := hA
  obtain ⟨M, hM, rfl⟩ := hB
  have hpos : 0 < n := hN.trans hn
  exact hmain n hn s t u hs ht hu _ _ _ hL.bounded hL.lines (incidence_generates L)
    hM.bounded hM.lines (incidence_generates M)
    ((incidence_gram L hpos).trans (incidence_gram M hpos).symm)

end
end BlockLaws.Examples
