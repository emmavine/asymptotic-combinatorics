module

public import ProperPlex.Phases.Slice
public import ProperPlex.SteinerArithmetic.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The reflection estimate on a Steiner system -/

@[expose] public section

noncomputable section

namespace ProperPlex.Phases

open Finset SteinerArithmetic
open scoped ComplexConjugate

variable {n : ℕ} {B : System n}

theorem steiner_defect (hB : IsSteiner B) (θ : Fin n → ℝ) (v : Fin n) :
    ‖defect (signal θ) (turn (θ v))‖ ^ 2 ≤
      (rho n : ℝ) * (256 * starSum (steiner B) (fun e => turnDist (cellSum (steiner B) θ e) ^ 2) v) := by
  unfold signal
  rw [split_defect hB (fun u => turn (θ u)) v]
  refine (norm_sum_sq _ _).trans ?_
  rw [hB.regular v]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold starSum
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  obtain ⟨u, w, huw, hp⟩ := partners hB he
  rw [hp, sum_pair huw]
  have hr := pair_reflect (turn_norm (θ v)) (turn_norm (θ u)) (turn_norm (θ w))
  rw [← turn_add, ← turn_add, ← cell_of_partners θ he huw hp] at hr
  have hc := hr.trans (mul_le_mul_of_nonneg_left (chord_upper _) (by norm_num))
  exact (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (by ring)

theorem steiner_error (hB : IsSteiner B) (θ : Fin n → ℝ) :
    (∑ v, ‖turn (θ v) * signal θ - conj (signal θ)‖ ^ 2) ≤
      (n : ℝ) * (1536 * (energy (steiner B) θ + 1)) := by
  let H (e : ↥B) := turnDist (cellSum (steiner B) θ e) ^ 2
  calc
    _ ≤ ∑ v, (8 + 512 * (rho n : ℝ) * starSum (steiner B) H v) := by
      refine sum_le_sum fun v _ => ?_
      have ht := align (turn_norm (θ v)) (signal θ)
      have hd : ‖defect (signal θ) (turn (θ v))‖ ^ 2 ≤
          (rho n : ℝ) * (256 * starSum (steiner B) H v) :=
        steiner_defect hB θ v
      refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
      nlinarith only [hd, sq_nonneg (2 - ‖defect (signal θ) (turn (θ v))‖)]
    _ = (n : ℝ) * 8 + 512 * (rho n : ℝ) * (3 * energy (steiner B) θ) := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
        (triples.steiner_card hB).sum_stars, nsmul_eq_mul, Nat.cast_ofNat]
      rfl
    _ ≤ _ := by
      have hr : (rho n : ℝ) ≤ n := by exact_mod_cast (show rho n ≤ n by unfold rho; omega)
      have ht := mul_le_mul_of_nonneg_right hr (energy_nonneg (steiner B) θ)
      linarith only [ht, Nat.cast_nonneg (α := ℝ) n]

end ProperPlex.Phases

end
