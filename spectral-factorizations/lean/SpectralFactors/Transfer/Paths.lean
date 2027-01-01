module

public import SpectralFactors.Transfer.Move

@[expose] public section

/-! Direct transfers and detours with injectively assigned intermediate positions. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Transfer

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {C Q E : I → Edges V} {q : I → ℤ} {s t i : I} {m K D : ℝ}

def budget (σ : Equiv.Perm I) (s t : I) (i : I) :=
  bill s t i + 2 * bill s t (σ.symm i)

lemma through (σ : Equiv.Perm I) (s t i : I) :
    bill s (σ s) i + bill (σ s) t i ≤ budget σ s t i := by
  have he : unitAt (σ s) i = unitAt s (σ.symm i) := by
    unfold unitAt
    simp [Equiv.symm_apply_eq]
  unfold budget bill
  omega

lemma before (σ : Equiv.Perm I) (s t i : I) :
    bill s (σ s) i ≤ budget σ s t i :=
  (Nat.le_add_right _ _).trans (through σ s t i)

theorem path {σ : Equiv.Perm I} (h : Supply G C E m K D)
    (hr : Routes C E m K D σ) (hv : Valid G E Q) (hc : Close C Q m K)
    (hst : s ≠ t)
    (hp : ∀ i, ((gap (C i) (Q i)).card : ℝ) + budget σ s t i ≤ m) :
    ∃ Q', Move G C E Q Q' K s t (budget σ s t) := by
  rcases hr s t hst with hst|⟨hs,ht⟩
  · obtain ⟨Q',h'⟩ := direct h hv hc hst
    exact ⟨Q',h'.mono (fun i => Nat.le_add_right _ _)⟩
  obtain ⟨R,hR⟩ := direct h hv hc hs
  have hc' : Close C R m K := by
    apply hR.close
    intro i
    apply le_trans _ (hp i)
    gcongr
    exact before σ s t i
  obtain ⟨Q',h'⟩ := direct h hR.valid hc' ht
  exact ⟨Q',hR.compose h' (through σ s t)⟩

end Transfer

end

end SpectralFactors
