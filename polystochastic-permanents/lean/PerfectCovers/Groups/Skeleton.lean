module

public import PerfectCovers.Groups.Statement

@[expose] public section

/-! A decomposition of the lower bound and the converse stability argument. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

def LatinLaw : Prop := ∀ n : ℕ, ∀ A : Square n, Admissible A → IsLatin A

def Available : Prop :=
  ∀ n : ℕ, 0 < n → Odd n ∨ 4 ∣ n → ∃ A : Square n, Admissible A

/-- Exactly n selected representatives give unit contributions. -/
def CharacterContribution : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Square n, Admissible A → ∀ ε : ℝ, 0 ≤ ε →
    ∀ B : Finset (Point n), Representatives (graph A) ε AllBlocks B →
      ∃ D ⊆ B, D.card = n ∧ ∀ u ∈ D, ‖form (graph A) u‖ = 1 ∧ Z u = 1

def AbsoluteCost : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible A →
    |(count L n : ℝ) - (count A n : ℝ) * (1 - (editDistance L A : ℝ) / n)| ≤
      C * ((editDistance L A : ℝ) / n)^2 * latinTop n

theorem sharp_orders (hl : LatinLaw) (ho : Available) (ha : AdmissibleSharp) : LatinSharp := by
  intro δ hδ
  obtain ⟨N,hN,h⟩ := ha δ hδ
  refine ⟨N,hN,?_⟩
  intro n hn hmod
  obtain ⟨A,hA⟩ := ho n (hN.trans hn) hmod
  exact ⟨A,hl _ _ hA,h _ hn A hA⟩

theorem of_steps (hl : LatinLaw) (ho : Available) (hc : CharacterContribution)
    (ht : CharacterContribution → FullFormula → FineSeparation → AdmissibleSharp)
    (he : EditBound) (ha : AbsoluteCost)
    (hr : AdmissibleSharp → EditBound → ReverseStability)
    (hq : AdmissibleSharp → AbsoluteCost → EditCost)
    (hs : AdmissibleSharp → EditCost → StrictLoss)
    (hf : FullFormula) (hd : FineSeparation) :
    AdmissibleSharp ∧ LatinSharp ∧ ReverseStability ∧ EditCost ∧ StrictLoss := by
  have h := ht hc hf hd
  have hq' := hq h ha
  exact ⟨h,sharp_orders hl ho h,hr h he,hq',hs h hq'⟩

end

end PerfectCovers.Groups
