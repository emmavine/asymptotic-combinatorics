module

public import ProperPlex.Phases.SteinerGauge
public import ProperPlex.Phases.SteinerQuad
import Mathlib.Tactic.Linarith

/-! # The separation alternative on a Steiner system -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Phases

variable {n : ℕ} {B : System n}

theorem IsSteiner.high_close (hB : IsSteiner B) (hn : phaseOrder ≤ n) (θ : Fin n → ℝ)
    (hhi : (n : ℝ) / 2 ≤ ‖signal θ‖) : Close phaseC n (steiner B) (steinerGauges hB) θ := by
  have hn' : 9 ≤ n := le_trans (by decide : 9 ≤ phaseOrder) hn
  obtain ⟨β, hb⟩ := high_signal (by omega) _ _ _ (steiner_error hB θ) hhi
  obtain ⟨γ, hg, hs⟩ := steiner_centre hB hn' θ β hb
  refine ⟨fun _ => γ, ⟨γ, hg, fun _ => rfl⟩, ?_⟩
  change (n : ℝ) * spread θ γ ≤ phaseC * energy (steiner B) θ
  unfold phaseC
  rcases le_or_gt 1 (energy (steiner B) θ) with he | he
  · linarith
  · have hn'' : (10 : ℝ) ^ 9 ≤ n := by unfold phaseOrder at hn; exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hn'' (spread_nonneg θ γ)
    have hsmall : spread θ γ ≤ 1 / 12 := by linarith only [he, hs, hh]
    linarith only [steiner_short hB hn' θ γ hg hsmall, energy_nonneg (steiner B) θ]

theorem IsSteiner.far_signal (hB : IsSteiner B) (hn : phaseOrder ≤ n) (θ : Fin n → ℝ)
    (hf : ¬Close phaseC n (steiner B) (steinerGauges hB) θ) :
    ‖signal θ‖ ^ 2 ≤ phaseC * (energy (steiner B) θ + 1) := by
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < phaseOrder) hn
  have hlo : ‖signal θ‖ ≤ (n : ℝ) / 2 :=
    le_of_not_ge (fun hh => hf (hB.high_close hn θ hh))
  have hs := low_signal hn' _ _ _ (steiner_error hB θ) hlo
  unfold phaseC
  linarith only [hs, energy_nonneg (steiner B) θ]

def IsSteiner.phaseSlice (hB : IsSteiner B) (hn : phaseOrder ≤ n) :
    Slice n (steiner B) (steinerGauges hB) where
  index := id
  inj := Function.injective_id
  constant := by
    rintro γ ⟨β, _, hg⟩
    exact ⟨β, hg⟩
  far := hB.far_signal hn

end ProperPlex

end
