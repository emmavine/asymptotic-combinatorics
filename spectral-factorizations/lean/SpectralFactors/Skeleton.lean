module

public import SpectralFactors.Statement

@[expose] public section

/-! Reduction to edge expansion, two lower bounds and a universal upper bound. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The passage from Rayleigh's inequality to ordinary edge boundaries. -/
def SpectralStep : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Edges V) (d : ℕ) (u : ℝ),
    Simple G → Regular G d → 0 ≤ u → UpperGap G d u → Expands G univ (u * d / 2)

/-- Existence by edge expansion, with no counting hypothesis. -/
def BoundaryExistence : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∀ (V : Type) [Fintype V] [Nonempty V], Even (Fintype.card V) →
    ∀ G : Edges V, Simple G → Regular G d → Expands G univ ((d : ℝ) ^ (-a) * d / 2) →
      ∃ F, Factorization G d F

variable {V : Type} [Fintype V]

def Near (G : Edges V) (b : ℝ) : Prop :=
  ∃ S : Finset V, ((G \ cut G S).card : ℝ) ≤ b * G.card

def rate (G : Edges V) (d : ℕ) : ℝ :=
  Real.log (col G d) / ((Fintype.card V : ℝ) * d / 2)

def lower (G : Edges V) (d : ℕ) (c K : ℝ) : Prop :=
  Real.log d - 2 - K * (d : ℝ) ^ (-c) ≤ rate G d

def Branch (near : Prop) (b : ℝ) (G : Edges V) : Prop :=
  if near then Near G b else ¬ Near G b

def LowerStep (near : Prop) (a t c K : ℝ) (d₀ : ℕ) : Prop :=
  ∀ d ≥ d₀, ∀ (W : Type) [Fintype W] [Nonempty W], Even (Fintype.card W) →
    ∀ G : Edges W, Simple G → Regular G d → Expands G univ ((d : ℝ) ^ (-a) * d / 2) →
    Branch near ((d : ℝ) ^ (-t)) G → lower G d c K

def UpperStep (c K : ℝ) (d₀ : ℕ) : Prop :=
  ∀ d ≥ d₀, ∀ (W : Type) [Fintype W] [Nonempty W],
    ∀ G : Edges W, Simple G → Regular G d → 0 < col G d →
    rate G d ≤ Real.log d - 2 + K * (d : ℝ) ^ (-c)

theorem col_pos_iff (G : Edges V) (d : ℕ) :
    0 < col G d ↔ ∃ F, Factorization G d F := by
  simp [col, card_pos, Finset.Nonempty]

theorem assemble_existence (hs : SpectralStep) (hb : BoundaryExistence) : Existence := by
  obtain ⟨a, ha, d₀, h⟩ := hb
  refine ⟨a,ha,d₀,?_⟩
  intro d hd W _ _ hev G hG hreg hg
  exact h d hd W hev G hG hreg (hs W G d _ hG hreg (by positivity) hg)

theorem assemble_boundary {a t c K : ℝ} {d₀ : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hK : 0 < K)
    (he : ∀ d ≥ d₀, ∀ (W : Type) [Fintype W] [Nonempty W], Even (Fintype.card W) →
      ∀ G : Edges W, Simple G → Regular G d → Expands G univ ((d : ℝ) ^ (-a) * d / 2) →
        ∃ F, Factorization G d F)
    (hn : LowerStep True a t c K d₀) (hf : LowerStep False a t c K d₀)
    (hu : UpperStep c K d₀) : BoundaryCounting := by
  refine ⟨a,c,K,ha,hc,hK,d₀,?_⟩
  intro d hd W _ _ hev G hG hr hx
  have hp := (col_pos_iff G d).2 (he d hd W hev G hG hr hx)
  have hlo : lower G d c K := by
    by_cases h : Near G ((d : ℝ) ^ (-t))
    · exact hn d hd W hev G hG hr hx (by simpa [Branch] using h)
    · exact hf d hd W hev G hG hr hx (by simpa [Branch] using h)
  refine ⟨hp, abs_le.mpr ?_⟩
  change _ ≤ rate G d - _ ∧ rate G d - _ ≤ _
  unfold lower at hlo
  have hhi := hu d hd W G hG hr hp
  constructor <;> linarith

theorem assemble_counting (hs : SpectralStep) (hb : BoundaryCounting) : Counting := by
  obtain ⟨a,c,K,ha,hc,hK,d₀,h⟩ := hb
  refine ⟨a,c,K,ha,hc,hK,d₀,?_⟩
  intro d hd W _ _ hev G hG hr hg
  exact h d hd W hev G hG hr (hs W G d _ hG hr (by positivity) hg)

end

end SpectralFactors
