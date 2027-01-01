module

public import ProperPlex.Phases.LatinEstimates
public import ProperPlex.Phases.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The separation alternative on each of the three Latin types -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset LatinParity Phases
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n}

theorem IsLatin.high_close (hL : IsLatin L) (hn : 0 < n) (θ : Fin 3 × Fin n → ℝ)
    (i : Fin 3) (hhi : (n : ℝ) / 2 ≤ ‖signal (part θ i)‖) :
    Close phaseC n (latin L) (latinGauges L) θ := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨b, c, h⟩ := triple_from i
  obtain ⟨u, hu⟩ := high_signal hn _ _ _ (latin_error hL θ h.rotate.swap) hhi
  obtain ⟨v, hv⟩ := high_signal hn _ _ _ (latin_error hL θ h.rotate.rotate) hhi
  have hw := latin_missing hL θ h u v
  let β (k : Fin 3) := if k = b then u else if k = c then v else -(u + v)
  have hi : β i = -(u + v) := by simp [β, h.ib, h.ic]
  have hb : β b = u := by simp [β]
  have hc : β c = v := by simp [β, h.bc.symm]
  let γ (p : Fin 3 × Fin n) := β p.1
  refine ⟨γ, ⟨β, ?_, fun _ _ => rfl⟩, ?_⟩
  · apply Turns.of_eq
    rw [h.total, hi, hb, hc]
    ring
  · have hs : (∑ p, turnDist (θ p - γ p) ^ 2) = ∑ k, spread (part θ k) (β k) := by
      rw [Fintype.sum_prod_type]
      rfl
    rw [hs, h.total, hi, hb, hc]
    unfold phaseC
    linarith only [hu, hv, hw, energy_nonneg (latin L) θ]

/-- Every mean on a non-close phase is small. This bound holds without
a preliminary restriction on the energy. -/
theorem IsLatin.far_signal (hL : IsLatin L) (hn : 0 < n) (θ : Fin 3 × Fin n → ℝ)
    (hf : ¬Close phaseC n (latin L) (latinGauges L) θ) (i : Fin 3) :
    ‖signal (part θ i)‖ ^ 2 ≤ phaseC * (energy (latin L) θ + 1) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨b, c, h⟩ := triple_from i
  have hlo : ‖signal (part θ b)‖ ≤ (n : ℝ) / 2 :=
    le_of_not_ge (fun hh => hf (hL.high_close hn θ b hh))
  have hs := low_signal hn _ _ _ (latin_error hL θ h.rotate.swap) hlo
  unfold phaseC
  linarith only [hs, energy_nonneg (latin L) θ]

/-- Any of the three Latin types supplies a projection for packing. -/
def IsLatin.phaseSlice (hL : IsLatin L) (hn : 0 < n) (i : Fin 3) :
    Slice n (latin L) (latinGauges L) where
  index x := (i, x)
  inj := fun _ _ he => congrArg Prod.snd he
  constant := by
    rintro γ ⟨β, _, hg⟩
    exact ⟨β i, hg i⟩
  far := fun θ hf => hL.far_signal hn θ hf i

end ProperPlex

end
