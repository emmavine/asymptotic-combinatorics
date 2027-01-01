module

public import ProperPlex.Phases.SteinerEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adjusting a concentration centre to a Steiner gauge -/

@[expose] public section

noncomputable section

namespace ProperPlex.Phases

open Finset SteinerArithmetic

variable {n : ℕ} {B : System n}

theorem centre_discrepancy (hB : IsSteiner B) (θ : Fin n → ℝ) (β : ℝ) :
    (Fintype.card (↥B) : ℝ) * turnDist (3 * β) ^ 2 ≤
      2 * energy (steiner B) θ + 6 * rho n * spread θ β := by
  let f (v : Fin n) := θ v - β
  let H (v : Fin n) := turnDist (f v) ^ 2
  calc
    _ = ∑ _e : ↥B, turnDist (3 * β) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ e, (2 * turnDist (cellSum (steiner B) θ e) ^ 2 +
        6 * cellSum (steiner B) H e) := by
      refine sum_le_sum fun e _ => ?_
      have he : cellSum (steiner B) θ e - cellSum (steiner B) f e = 3 * β := by
        unfold cellSum f
        rw [sum_sub_distrib, sub_sub_cancel, sum_const, triples.steiner_card hB e,
          nsmul_eq_mul, Nat.cast_ofNat]
      have h := turnDist_sub_sq_le (cellSum (steiner B) θ e) (cellSum (steiner B) f e)
      rw [he] at h
      have hb : turnDist (cellSum (steiner B) f e) ^ 2 ≤ 3 * cellSum (steiner B) H e := by
        have ht := turnDist_sum_sq_le (steiner B e) f
        rw [triples.steiner_card hB e, Nat.cast_ofNat] at ht
        exact ht
      linarith
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hB.regular.full.sum_letters, nsmul_eq_mul,
        mul_assoc 6 (rho n : ℝ)]
      rfl

theorem centre_square (hB : IsSteiner B) (hn : 9 ≤ n) (θ : Fin n → ℝ) (β : ℝ) :
    (n : ℝ) ^ 2 * turnDist (3 * β) ^ 2 ≤
      18 * energy (steiner B) θ + 18 * n * spread θ β := by
  have hc : 3 * (Fintype.card (↥B) : ℝ) = (rho n : ℝ) * n := by
    exact_mod_cast (show 3 * Fintype.card (↥B) = rho n * n by
      simpa using hB.regular.size (triples.steiner_card hB))
  have hr : (0 : ℝ) < rho n := by exact_mod_cast (show 0 < rho n by unfold rho; omega)
  have hl : (n : ℝ) ≤ 3 * rho n := by exact_mod_cast (show n ≤ 3 * rho n by unfold rho; omega)
  apply le_of_mul_le_mul_left _ hr
  calc
    _ = 3 * n * ((Fintype.card (↥B) : ℝ) * turnDist (3 * β) ^ 2) := by
      rw [show (rho n : ℝ) * ((n : ℝ) ^ 2 * turnDist (3 * β) ^ 2) =
        (rho n : ℝ) * n * (n * turnDist (3 * β) ^ 2) by ring, ← hc]
      ring
    _ ≤ 3 * n * (2 * energy (steiner B) θ + 6 * rho n * spread θ β) :=
      mul_le_mul_of_nonneg_left (centre_discrepancy hB θ β) (by positivity)
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_right hl (energy_nonneg (steiner B) θ)
      linarith only [he]

/-- The selected constant has integral triple and an additive error
which will be removed using the exact quadratic identity. -/
theorem steiner_centre (hB : IsSteiner B) (hn : 9 ≤ n) (θ : Fin n → ℝ) (β : ℝ)
    (hs : (n : ℝ) * spread θ β ≤ 1536 * (energy (steiner B) θ + 1)) :
    ∃ γ : ℝ, Turns (3 * γ) 0 ∧
      (n : ℝ) * spread θ γ ≤ 60000 * (energy (steiner B) θ + 1) := by
  let γ : ℝ := (round (3 * β) : ℝ) / 3
  have hd : turnDist (γ - β) ≤ turnDist (3 * β) := by
    rw [turnDist_sub_comm]
    refine (turnDist_le_abs _).trans ?_
    have he : β - γ = (3 * β - round (3 * β)) / 3 := by unfold γ; ring
    rw [he, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    unfold turnDist
    linarith [abs_nonneg (3 * β - (round (3 * β) : ℝ))]
  have hsp : spread θ γ ≤ 2 * (spread θ β + (n : ℝ) * turnDist (3 * β) ^ 2) := by
    calc
      _ ≤ ∑ v, 2 * (turnDist (θ v - β) ^ 2 + turnDist (3 * β) ^ 2) := by
        refine sum_le_sum fun v _ => ?_
        have h := turnDist_sub_sq_le (θ v - β) (γ - β)
        rw [sub_sub_sub_cancel_right] at h
        have ht := pow_le_pow_left₀ (turnDist_nonneg _) hd 2
        linarith
      _ = _ := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
  refine ⟨γ, ⟨round (3 * β), by unfold γ; ring⟩, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg n)
  linarith only [hh, hs, centre_square hB hn θ β, energy_nonneg (steiner B) θ]

end ProperPlex.Phases

end
