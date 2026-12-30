module

public import PermutationDecompositions.Criterion
public import PermutationDecompositions.Data

@[expose] public section

/-! The three inputs to the common reduction. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Decomp Realization

def CubeInput : Prop :=
  ∀ {V A ι : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} (M : Moves G A ι), M.Room 1701 →
    ∀ {I J : Finset V}, Sides G I J → ∀ {a R : ℝ} {w : ℕ}, 2 ≤ R →
      2 / (Fintype.card A : ℝ) ≤ (w : ℝ)^(-a) →
      ∃ ν, PatternLaw a R (1/2) w G (Fintype.card A) I J ν

def LocalInput : Prop :=
  ∀ {V A ι : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} (M : Moves G A ι),
    ∀ {H : ℝ}, 0 ≤ H → M.Thin H → ∀ {k b : ℝ}, 1 ≤ k →
      4 * H * Real.log (2*k) ≤ b^2 * (Fintype.card A : ℝ) * Real.log 2 →
      ∀ S T : Finset V, (S.card : ℝ) ≤ k → (T.card : ℝ) ≤ k →
        LocalNormLE (walkMatrix G (Fintype.card A)) S T b

def GapInput : Prop :=
  ∀ {V A ι : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} (_ : Moves G A ι) {L c : ℝ}, Control G L → 0 ≤ c →
    2 * Fintype.card A * L * c ≤ 1 →
      IsRegular G (Fintype.card A) ∧ ∃ I J, Sides G I J ∧
        HasBlockGap (walkMatrix G (Fintype.card A)) I J c

/-- All analytic conditions at the scale of a single member of the family. -/
structure Bounds (a B R : ℝ) (nn : ℕ → ℕ) (w d : ℕ) (L H : ℝ) : Prop where
  scale : 1 ≤ w
  degree : (d : ℝ) ≤ (w : ℝ)^R
  partner : 2 / (d : ℝ) ≤ (w : ℝ)^(-a)
  gap : 2 * d * L * (w : ℝ)^(-B) ≤ 1
  localSize : ∀ E : ℕ, nn E ≤ w →
    4 * H * Real.log (2*(w : ℝ)^E) ≤ ((w : ℝ)^(-a))^2 * d * Real.log 2

def Reduction : Prop :=
  ∀ (a B R : ℝ), 0 < a → a < 1 → 1 ≤ B → 2 ≤ R → ∀ (nn : ℕ → ℕ) (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ {V A ι : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι] [DecidableEq ι]
      {G : SimpleGraph V} (M : Moves G A ι) {L H : ℝ}, N ≤ Fintype.card V →
      Bounds a B R nn (scale V) (Fintype.card A) L H →
      M.Room 1701 → 0 ≤ H → M.Thin H → Control G L → Estimate G (Fintype.card A) ε

theorem sufficient (cube : CubeInput) (loc : LocalInput) (gap : GapInput) : Reduction := by
  intro a B R ha ha' hB hR nn ε hε
  obtain ⟨N,hN⟩ := criterion a B R ha ha' hB (by linarith) nn ε hε
  refine ⟨N,?_⟩
  intro V A ι _ _ _ _ _ _ _ _ G M L H hV b hroom hH ht hc
  obtain ⟨hd,I,J,hs,hg⟩ := gap M hc (by positivity) b.gap
  apply hN V G _ I J hV _ (cube M hroom hs hR b.partner)
  refine ⟨hd,hs.shape,hg,?_,b.degree⟩
  intro E hE S _ T _ hS hT
  have hw : (1:ℝ) ≤ scale V := by exact_mod_cast b.scale
  exact loc M hH ht (one_le_pow₀ hw) (b.localSize E hE) S T hS hT

end

end PermutationDecompositions
