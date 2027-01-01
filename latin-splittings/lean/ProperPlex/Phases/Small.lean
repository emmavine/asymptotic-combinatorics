module

public import ProperPlex.Phases.Latin
public import ProperPlex.Phases.Steiner
public import ProperPlex.Phases.Packed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # At linear energy there are at most twice the order many separated phases -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Phases SteinerArithmetic

variable {n : ℕ}

namespace Phases.Slice

variable {V E I : Type} [Fintype V] [Fintype E] {A : E → Finset V} {ok : ℕ → Prop}
    {Γ : Gauges A ok} (s : Slice n A Γ)

/-- Restrict to the chosen letters and take the complex exponential. -/
def samples (θ : I → V → ℝ) (i : I) (x : Fin n) : ℂ := turn (θ i (s.index x))

theorem samples_norm (θ : I → V → ℝ) (i : I) (x : Fin n) : ‖s.samples θ i x‖ = 1 :=
  turn_norm _

theorem samples_corr (θ : I → V → ℝ) {D : ℝ} (he : ∀ i, energy A (θ i) ≤ D)
    (hs : Separated phaseC n A Γ θ) (i j : I) (hij : i ≠ j) :
    ‖corr (s.samples θ) i j‖ ^ 2 ≤ phaseC * (4 * D + 1) := by
  have heq : corr (s.samples θ) i j = signal ((θ i - θ j) ∘ s.index) := by
    simp only [corr, samples, signal, Function.comp_apply, Pi.sub_apply, turn_sub]
  rw [heq]
  refine (s.far _ (hs i j hij)).trans ?_
  apply mul_le_mul_of_nonneg_left _ phaseC_pos.le
  linarith only [energy_sub_le A (θ i) (θ j), he i, he j]

include s in
theorem smallPacking (hn : phaseOrder ≤ n) : SmallPacking phaseC phasec n A Γ := by
  intro I _ θ he hs
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < phaseOrder) hn
  have hlarge : (10 : ℝ) ^ 9 ≤ n := by unfold phaseOrder at hn; exact_mod_cast hn
  have hoff (i j : I) (hij : i ≠ j) :
      ‖corr (s.samples θ) i j‖ ^ 2 ≤ (n : ℝ) / 2 := by
    refine (s.samples_corr θ he hs i j hij).trans ?_
    unfold phaseC phasec
    linarith
  have hX : 0 < Fintype.card (Fin n) := by simpa using hn'
  have hT : (0 : ℝ) ≤ n / 2 := by positivity
  have ht : 2 * (Fintype.card (Fin n) : ℝ) * ((n : ℝ) / 2) ≤ (Fintype.card (Fin n) : ℝ) ^ 2 := by
    rw [Fintype.card_fin]
    exact le_of_eq (by ring)
  simpa only [Fintype.card_fin] using
    packing (s.samples θ) (s.samples_norm θ) id
      (fun x y h i => congrArg (s.samples θ i) h) hX hT hoff ht

end Phases.Slice

theorem IsLatin.smallPacking {L : Square n} (hL : IsLatin L) (hn : phaseOrder ≤ n) :
    SmallPacking phaseC phasec n (latin L) (latinGauges L) :=
  (hL.phaseSlice (lt_of_lt_of_le (by decide : 0 < phaseOrder) hn) 0).smallPacking hn

theorem IsSteiner.smallPacking {B : System n} (hB : IsSteiner B) (hn : phaseOrder ≤ n) :
    SmallPacking phaseC phasec n (steiner B) (steinerGauges hB) :=
  (hB.phaseSlice hn).smallPacking hn

end ProperPlex

end
