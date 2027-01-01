module

public import SpectralFactors.Flow.Statement

@[expose] public section

/-! Reduction to capacities, assignment and decoding. -/

namespace SpectralFactors.Flow

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type}

/-- An edge assigned on the left will be retained. -/
def demand (J : Edges V) (A : Finset V) (g : V → ℤ) (x : V) : ℤ :=
  if x ∈ A then g x else (deg J x : ℤ) - g x

def Feasible (J : Edges V) (U : Finset V) (f : V → ℤ) : Prop :=
  (∑ x ∈ U, f x) = J.card ∧
  ∀ S ⊆ U, ((induced J S).card : ℤ) ≤ ∑ x ∈ S, f x

def Assigned (J : Edges V) (U : Finset V) (f : V → ℤ) (owner : ↥J → V) : Prop :=
  (∀ e, owner e ∈ e.val) ∧
  ∀ x ∈ U, ((univ.filter fun e => owner e = x).card : ℤ) = f x

def CapacityBound : Prop :=
  ∀ {V : Type} {J : Edges V} {U A : Finset V} {g : V → ℤ} {z β b : ℝ},
    Simple J → Carried J U → cut J A = J → Expands J U b →
    0 ≤ b → 0 ≤ β → β ≤ z → z ≤ 1 - β →
    (∑ x ∈ U ∩ A, g x) = (∑ x ∈ U \ A, g x) →
    (∀ x ∈ U, |(g x : ℝ) - z * deg J x| ≤ β * b) →
      Feasible J U (demand J A g)

def AssignmentStep : Prop :=
  ∀ {V : Type} {J : Edges V} {U : Finset V} {f : V → ℤ},
    Carried J U → Feasible J U f → ∃ owner, Assigned J U f owner

def DecodeStep : Prop :=
  ∀ {V : Type} {J : Edges V} {U A : Finset V} {g : V → ℤ} {owner : ↥J → V},
    Simple J → cut J A = J → Assigned J U (demand J A g) owner →
      ∃ K ⊆ J, ∀ x ∈ U, (deg K x : ℤ) = g x

theorem assemble (hc : CapacityBound) (ha : AssignmentStep) (hd : DecodeStep) :
    Prescribed := by
  intro V J U A g z β b hs hu hA he hb hβ h₁ h₂ hsum herr
  obtain ⟨owner,ho⟩ := ha hu (hc hs hu hA he hb hβ h₁ h₂ hsum herr)
  exact hd hs hA ho
end

end SpectralFactors.Flow
