module

public import SpectralFactors.Allocate.Statement

@[expose] public section

/-! Reduction to a common allocation and a single perfect matching. -/

namespace SpectralFactors.Allocate

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double Bisect Reopen

def AllocationStep : Prop :=
  ∀ {V : Type} [Fintype V] {R : Edges V} {d D s : ℕ} {p a ε t Q h δ η L : ℝ}
    {P J : Fin D → Edges V} {T : Fin D → Finset V},
    Setup d D s p a ε t Q h δ η L → Simple R → Regular R s → Holes R P J T d s a ε p →
    ∃ B : Fin D → Edges V, (∀ i, B i ⊆ induced R (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (∀ i, Close (B i) (T i) Q η) ∧
      (∀ i, Expands (copies (B i)) (tube (T i)) h)

def MatchingStep : Prop :=
  ∀ {V : Type} [Fintype V] {B : Edges V} {U : Finset V} {d : ℕ} {Q h η L : ℝ},
    Rules d L Q h η (1/2) → 1 + η ≤ h/256 →
    Simple B → Carried B U → Even U.card → Close B U Q η →
    Expands (copies B) (tube U) h → ∃ F ⊆ B, ∀ x ∈ U, deg F x = 1

theorem assemble (ha : AllocationStep) (hm : MatchingStep) : DisjointMatchings := by
  intro V _ R d D s p a ε t Q h δ η L P J T r hs hr hh
  obtain ⟨B,hB,hd,hc,he⟩ := ha r hs hr hh
  have hf (i : Fin D) : ∃ F ⊆ B i, ∀ x ∈ T i, deg F x = 1 :=
    hm r.bisect r.slack ((hs.induced _).sub (hB i))
      ((induced_carried _ _).sub (hB i)) (hh.even i) (hc i) (he i)
  choose F hF ho using hf
  exact ⟨F,fun i => (hF i).trans (hB i),ho,
    fun i j h => (hd i j h).mono (hF i) (hF j)⟩
end

end SpectralFactors.Allocate
