module

public import ProperPlex.Phases.Short
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closeness as an equivalence relation on energy sublevels -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {A : E → Finset V} {ok : ℕ → Prop}
    {Γ : Gauges A ok} {C c D : ℝ} {θ η ξ : V → ℝ}

@[simp] theorem Close.zero (C : ℝ) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) :
    Close C n A Γ 0 := by
  exact ⟨0, Γ.zero, by simp⟩

theorem Close.refl (C : ℝ) (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) (θ : V → ℝ) :
    Close C n A Γ (θ - θ) := by
  rw [sub_self]
  exact Close.zero _ _ _ _

theorem Close.neg (h : Close C n A Γ θ) : Close C n A Γ (-θ) := by
  obtain ⟨γ, hγ, he⟩ := h
  refine ⟨-γ, Γ.neg hγ, ?_⟩
  simpa only [Pi.neg_apply, neg_sub_neg, turnDist_sub_comm (γ _), energy_neg] using he

theorem Close.symm (h : Close C n A Γ (θ - η)) : Close C n A Γ (η - θ) := by
  simpa only [neg_sub] using h.neg

/-- Sublevel set formulation with an arbitrary energy bound. -/
theorem CloseTrans.equivalence (h : CloseTrans C c n A Γ) (hD : D ≤ c * (n : ℝ) ^ 2) :
    Equivalence (fun θ η : {θ : V → ℝ // energy A θ ≤ D} => Close C n A Γ (θ.val - η.val)) where
  refl θ := Close.refl _ _ _ _ _
  symm hab := Close.symm hab
  trans {θ η ξ} hab hbc := h _ _ _ (θ.2.trans hD) (η.2.trans hD) (ξ.2.trans hD) hab hbc

namespace Phases

theorem lift_error (hn : 0 < n) (hθ : energy A θ ≤ phasec * (n : ℝ) ^ 2)
    (hη : energy A η ≤ phasec * (n : ℝ) ^ 2)
    (h : Close phaseC n A Γ (θ - η)) :
    ∃ γ, Γ.mem γ ∧ (∑ v, turnDist ((θ - η) v - γ v) ^ 2) ≤ 4 * phaseC * phasec * n := by
  obtain ⟨γ, hγ, he⟩ := h
  refine ⟨γ, hγ, ?_⟩
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0 : ℝ) < n)
  unfold phaseC at he ⊢
  linarith only [he, hθ, hη, energy_sub_le A θ η]

theorem composed_error (θ η ξ γ δ : V → ℝ) :
    (∑ v, turnDist ((θ - ξ) v - (γ + δ) v) ^ 2) ≤
      2 * ((∑ v, turnDist ((θ - η) v - γ v) ^ 2) + ∑ v, turnDist ((η - ξ) v - δ v) ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun v _ => ?_
  have h := turnDist_sub_sq_le ((θ - η) v - γ v) (-((η - ξ) v - δ v))
  rw [turnDist_neg, sub_neg_eq_add, show (θ - η) v - γ v + ((η - ξ) v - δ v) =
    (θ - ξ) v - (γ + δ) v by simp only [Pi.sub_apply, Pi.add_apply]; ring] at h
  exact h

namespace Slice

variable (s : Slice n A Γ)

include s in
theorem closeTrans (hn : phaseOrder ≤ n) : CloseTrans phaseC phasec n A Γ := by
  intro θ η ξ hθ hη hξ h₁ h₂
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < phaseOrder) hn
  obtain ⟨γ, hγ, hγ'⟩ := lift_error hn' hθ hη h₁
  obtain ⟨δ, hδ, hδ'⟩ := lift_error hn' hη hξ h₂
  refine s.close_of_short hn (θ - ξ) (γ + δ) (Γ.add hγ hδ) ?_ ?_
  · refine (composed_error θ η ξ γ δ).trans ?_
    unfold phaseC phasec at hγ' hδ'
    linarith only [hγ', hδ', Nat.cast_nonneg (α := ℝ) n]
  · unfold phasec at hθ hξ
    linarith only [energy_sub_le A θ ξ, hθ, hξ, sq_nonneg (n : ℝ)]

end Slice
end Phases
end ProperPlex
end
