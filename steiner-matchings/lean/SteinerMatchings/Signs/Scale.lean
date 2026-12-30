module

public import SteinerMatchings.Signs.Mean

@[expose] public section

/-! Uniform constants for the phase and sign estimates. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- A fixed choice of margins, followed by a threshold in the sample size. -/
structure Scale (d n : ℕ) (τ η : ℝ) : Prop where
  dim : 4 ≤ d
  size : 4 * d ≤ n
  pos : 0 < τ
  small : (d : ℝ)^2 * τ ≤ 1 / 10000
  wide : 2 ≤ τ * (n : ℝ)
  eta_pos : 0 < η
  eta_small : η ≤ τ^2 / 100
  eta_le : η ≤ τ
  eta_max : η ≤ 1 / 64
  eta_budget : (2 + 64 * (d : ℝ)^2) * η ≤ 1 / 128

namespace Scale

variable {d n : ℕ} {τ η : ℝ}

theorem choose (d : ℕ) (hd : 4 ≤ d) :
    ∃ τ η : ℝ, 0 < η ∧ ∃ N : ℕ, d ≤ N ∧ ∀ n ≥ N, Scale d n τ η := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let τ : ℝ := (1 / 10000) / (d : ℝ)^2
  have ht : 0 < τ := by unfold τ; positivity
  let η := min (min (τ^2 / 100) τ) (min (1 / 64) ((1 / 128) / (2 + 64 * (d : ℝ)^2)))
  have he : 0 < η := by unfold η; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / τ)
  refine ⟨τ, η, he, max N (4 * d), by omega, ?_⟩
  intro n hn
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  refine ⟨hd, by omega, ht, ?_, ?_, he, ?_, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (d : ℝ)^2)).mp le_rfl
  · rw [mul_comm]
    exact (div_le_iff₀ ht).mp (hN.le.trans hnn)
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 2 + 64 * (d : ℝ)^2)]
    exact (min_le_right _ _).trans (min_le_right _ _)

variable (h : Scale d n τ η)

include h

theorem dn : d ≤ n := by have := h.size; omega
theorem d4 : (4 : ℝ) ≤ d := by exact_mod_cast h.dim
theorem n4 : (4 : ℝ) ≤ n := by exact_mod_cast h.dim.trans h.dn
theorem npos : (0 : ℝ) < n := by linarith [h.n4]
theorem dpos : (0 : ℝ) < d := by linarith [h.d4]
theorem twice : (2 : ℝ) * d ≤ n := by
  have := h.size
  exact_mod_cast (show 2 * d ≤ n by omega)

theorem dtau : (d : ℝ) * τ ≤ 1 / 10000 := by
  have h1 : (d : ℝ) ≤ (d : ℝ)^2 := by nlinarith [h.d4]
  exact (mul_le_mul_of_nonneg_right h1 h.pos.le).trans h.small

theorem tau : τ ≤ 1 / 10000 := by
  calc
    _ = 1 * τ := by ring
    _ ≤ (d : ℝ) * τ := mul_le_mul_of_nonneg_right (by linarith [h.d4]) h.pos.le
    _ ≤ _ := h.dtau

theorem large : 1 ≤ ((n : ℝ) - 1) * τ := by nlinarith [h.wide, h.tau]

theorem eta_square : 32 * η ≤ τ^2 := by linarith [h.eta_small, h.eta_pos]

end Scale

end

end SteinerMatchings.Signs
