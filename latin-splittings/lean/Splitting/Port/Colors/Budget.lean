module

/- Adapted from ProperPlex/Colors/Budget.lean of the library ProperPlex. -/

public import Splitting.Port.Colors.Base

/-! # The finite-scale estimates for the simultaneous law -/

@[expose] public section

noncomputable section

namespace ProperPlex.Colors

open Finset Selection

variable {m n r ρ : ℕ} {α η : ℝ} {k : Fin m → ℕ} {ok : ℕ → Prop}

/-- Pointwise error, cumulative error, and cost of exceptional cells. -/
structure Budget (α : ℝ) (m r : ℕ) (η : ℝ) : Prop where
  single : 100 / (r : ℝ) ^ 3 ≤ α / 4
  many : 100 * m / (r : ℝ) ^ 3 ≤ α / 4
  typical : 100 * m / (r : ℝ) ^ 3 ≤ α * η / 2
  cost : 18 ≤ α * η * r

theorem budget (hs : Scale n r) (ha : 0 < α) (hη : 0 < η) (hr : colorOrder α m η ≤ r) :
    Budget α m r η := by
  have hp : (0 : ℝ) < r := by exact_mod_cast hs.r_pos
  have h₁ := (div_le_iff₀ ha).mp (Nat.ceil_le.mp ((le_max_left _ _).trans hr))
  have h₂ := (div_le_iff₀ (mul_pos ha hη)).mp (Nat.ceil_le.mp ((le_max_right _ _).trans hr))
  have h₃ : (r : ℝ) ≤ (r : ℝ) ^ 3 := by
    exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) r
  have h₄ := mul_le_mul_of_nonneg_left h₃ ha.le
  have h₅ := mul_le_mul_of_nonneg_left h₃ (mul_pos ha hη).le
  have hm := Nat.cast_nonneg (α := ℝ) m
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hm, h₁, h₄]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h₁, h₄]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h₂, h₅]
  · linarith only [hm, h₂]

theorem share_ge (hk : Splitting.Sizes α ρ ok k) (hρ : 0 < ρ) (i : Fin m) :
    α ≤ (k i : ℝ) / ρ :=
  (le_div_iff₀ (by positivity : 0 < (ρ : ℝ))).mpr (hk.2 i).1

theorem shares_sum (hk : Splitting.Sizes α ρ ok k) (hρ : 0 < ρ) :
    ∑ i, (k i : ℝ) / ρ = 1 := by
  rw [← sum_div, ← Nat.cast_sum, hk.1, div_self (by positivity : (ρ : ℝ) ≠ 0)]

theorem error_sum (b : Fin m) (r : ℕ) :
    (∑ _i ∈ univ.erase b, 100 / (r : ℝ) ^ 3) ≤ 100 * m / (r : ℝ) ^ 3 := by
  have hc : ((univ.erase b).card : ℝ) ≤ m := by
    exact_mod_cast (card_le_univ (univ.erase b)).trans_eq (Fintype.card_fin m)
  rw [sum_const, nsmul_eq_mul, mul_comm 100 (m : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem one_error (b : Fin m) (r : ℕ) :
    100 / (r : ℝ) ^ 3 ≤ 100 * m / (r : ℝ) ^ 3 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := b.isLt; omega)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end ProperPlex.Colors

end
