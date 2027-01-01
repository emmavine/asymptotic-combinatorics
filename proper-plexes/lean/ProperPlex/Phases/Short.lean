module

public import ProperPlex.Phases.Slice
import Mathlib.Tactic.Linarith

/-! # Closeness from a short lift to a gauge -/

@[expose] public section

noncomputable section

namespace ProperPlex.Phases.Slice

open Finset SteinerArithmetic

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {A : E → Finset V} {ok : ℕ → Prop}
    {Γ : Gauges A ok} (s : Slice n A Γ)

/-- At low energy a far phase has a small signal. -/
theorem far_low (hn : phaseOrder ≤ n) (θ : V → ℝ)
    (he : energy A θ ≤ (n : ℝ) ^ 2 / 10 ^ 8) (hf : ¬Close phaseC n A Γ θ) :
    ‖signal (θ ∘ s.index)‖ ≤ (n : ℝ) / 2 := by
  have hb := s.far θ hf
  unfold phaseC at hb
  have hn' : (10 : ℝ) ^ 9 ≤ n := by unfold phaseOrder at hn; exact_mod_cast hn
  have hn'' := pow_le_pow_left₀ (by positivity) hn' 2
  by_contra! h
  have hs := pow_le_pow_left₀ (by positivity) h.le 2
  linarith only [hb, he, hn'', hs]

/-- Comparison with the distance over all vertices uses injectivity of the slice. -/
theorem chord_sum_le (θ γ : V → ℝ) (β : ℝ) (hb : ∀ x, γ (s.index x) = β) :
    (∑ x, ‖turn ((θ ∘ s.index) x) - turn β‖ ^ 2) ≤
      64 * ∑ v, turnDist (θ v - γ v) ^ 2 := by
  classical
  calc
    _ ≤ 64 * ∑ x, turnDist (θ (s.index x) - γ (s.index x)) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [hb]
      exact chord_sq_upper _ _
    _ = 64 * ∑ v ∈ univ.image s.index, turnDist (θ v - γ v) ^ 2 := by
      rw [sum_image s.inj.injOn]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (by norm_num)

include s in
theorem close_of_short (hn : phaseOrder ≤ n) (θ γ : V → ℝ) (hγ : Γ.mem γ)
    (hs : (∑ v, turnDist (θ v - γ v) ^ 2) ≤ (n : ℝ) / 1000)
    (he : energy A θ ≤ (n : ℝ) ^ 2 / 10 ^ 8) : Close phaseC n A Γ θ := by
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < phaseOrder) hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn'
  obtain ⟨β, hb⟩ := s.constant γ hγ
  by_contra hf
  have hlo := s.far_low hn θ he hf
  have hu := spread_chord hn' (θ ∘ s.index) β hlo
  linarith only [hp, hs, hu, s.chord_sum_le θ γ β hb]

include s in
theorem shortClose (hn : phaseOrder ≤ n) : ShortClose phaseC phasec n A Γ := by
  intro θ γ hγ hs he
  unfold phasec at hs he
  exact s.close_of_short hn θ γ hγ
    (by linarith only [hs, Nat.cast_nonneg (α := ℝ) n])
    (by linarith only [he, sq_nonneg (n : ℝ)])

end ProperPlex.Phases.Slice

end
