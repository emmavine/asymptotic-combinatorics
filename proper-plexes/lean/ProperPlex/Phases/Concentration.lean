module

public import ProperPlex.Phases.Wave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low sums and concentration

We centre at an actual member of the family minimizing the reflection
error. No argument of a complex number is needed.
-/

@[expose] public section

noncomputable section

namespace ProperPlex.Phases

open Finset SteinerArithmetic

variable {n : ℕ}

/-- Unnormalized sum of phase factors on one type. -/
def signal (f : Fin n → ℝ) : ℂ := ∑ x, turn (f x)

/-- Squared distance to a constant on one type. -/
def spread (f : Fin n → ℝ) (β : ℝ) : ℝ := ∑ x, turnDist (f x - β) ^ 2

theorem spread_nonneg (f : Fin n → ℝ) (β : ℝ) : 0 ≤ spread f β :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- A small signal stays far, in mean square, from each fixed unit point. -/
theorem spread_chord (hn : 0 < n) (f : Fin n → ℝ) (β : ℝ)
    (h : ‖signal f‖ ≤ (n : ℝ) / 2) :
    (n : ℝ) ≤ 4 * ∑ x, ‖turn (f x) - turn β‖ ^ 2 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : (n : ℝ) / 2 ≤ ‖∑ x, (turn (f x) - turn β)‖ := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, norm_sub_rev]
    have hb := norm_sub_norm_le ((n : ℂ) * turn β) (signal f)
    rw [norm_mul, turn_norm, mul_one, Complex.norm_natCast] at hb
    exact le_trans (by linarith : (n : ℝ) / 2 ≤ n - ‖signal f‖) hb
  have hu := (pow_le_pow_left₀ (by positivity) ht 2).trans
    (norm_sum_sq univ (fun x => turn (f x) - turn β))
  rw [card_univ, Fintype.card_fin] at hu
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem centred_chord (hn : 0 < n) (f : Fin n → ℝ) (S T : ℂ) :
    ∃ β : ℝ, ‖S‖ ^ 2 * (∑ x, ‖turn (f x) - turn β‖ ^ 2) ≤
      4 * ∑ x, ‖turn (f x) * S - T‖ ^ 2 := by
  let G (x : Fin n) := turn (f x) * S - T
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨w, _, hw⟩ := exists_min_image univ (fun x => ‖G x‖ ^ 2) hne
  refine ⟨f w, ?_⟩
  calc
    _ = ∑ x, ‖G x - G w‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      unfold G
      rw [sub_sub_sub_cancel_right, ← sub_mul, norm_mul, mul_pow, mul_comm]
    _ ≤ ∑ x, 2 * (‖G x‖ ^ 2 + ‖G w‖ ^ 2) :=
      sum_le_sum fun x _ => norm_sub_sq _ _
    _ ≤ 4 * ∑ x, ‖G x‖ ^ 2 := by
      rw [← mul_sum, sum_add_distrib]
      have hsum : (∑ _x : Fin n, ‖G w‖ ^ 2) ≤ ∑ x, ‖G x‖ ^ 2 := sum_le_sum hw
      linarith

/-- Small norm of the sum on one type forces small norm on the reflected type. -/
theorem low_signal (hn : 0 < n) (f : Fin n → ℝ) (S T : ℂ) {D : ℝ}
    (h : (∑ x, ‖turn (f x) * S - T‖ ^ 2) ≤ (n : ℝ) * D)
    (hlo : ‖signal f‖ ≤ (n : ℝ) / 2) : ‖S‖ ^ 2 ≤ 16 * D := by
  obtain ⟨β, hb⟩ := centred_chord hn f S T
  have h₁ := spread_chord hn f β hlo
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖S‖)
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0 : ℝ) < n)
  linarith

/-- A large norm on the reflected type concentrates the phases of the first type. -/
theorem high_signal (hn : 0 < n) (f : Fin n → ℝ) (S T : ℂ) {D : ℝ}
    (h : (∑ x, ‖turn (f x) * S - T‖ ^ 2) ≤ (n : ℝ) * D)
    (hhi : (n : ℝ) / 2 ≤ ‖S‖) :
    ∃ β : ℝ, (n : ℝ) * spread f β ≤ D := by
  obtain ⟨β, hb⟩ := centred_chord hn f S T
  have hs : 16 * spread f β ≤ ∑ x, ‖turn (f x) - turn β‖ ^ 2 := by
    rw [spread, mul_sum]
    exact sum_le_sum fun x _ => chord_sq_lower _ _
  have h₂ := mul_le_mul (pow_le_pow_left₀ (by positivity) hhi 2) hs
    (mul_nonneg (by norm_num) (spread_nonneg f β)) (sq_nonneg _)
  refine ⟨β, ?_⟩
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0 : ℝ) < n)
  linarith

end ProperPlex.Phases

end
