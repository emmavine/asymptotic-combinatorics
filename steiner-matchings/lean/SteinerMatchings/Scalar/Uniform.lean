module

public import SteinerMatchings.Scalar.Size

@[expose] public section

/-! Absorbing the finitely many indices where the gain has not yet started. -/

namespace SteinerMatchings.Scalar

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

variable {d R j n p M : ℕ} {C α t b τ H β K e : ℝ}

theorem absorb {L : ℕ} (hH : 1 ≤ H) (hL : H^6 < L) (j p : ℕ) :
    H^j ≤ H^L * gain H (j+p)^j := by
  rw [gain]
  split_ifs with h
  · have hh : 0 ≤ H := by linarith
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hH)
  · have he : j+p < L := by
      exact_mod_cast (lt_of_not_ge h).trans hL
    rw [one_pow, mul_one]
    exact pow_le_pow_right₀ hH (by omega)

theorem majorant : Majorant := by
  intro d R C α t h
  have hc := h.base
  have hh : 1 ≤ 4*C := by linarith
  obtain ⟨L,hL⟩ := exists_nat_gt ((4*C)^6)
  have hf : 0 < factor C d R := lt_of_lt_of_le zero_lt_one (factor_one h.dim hc R)
  have hb : 0 < 4*C := by linarith
  refine ⟨factor C d R * (4*C)^L, by positivity, ?_⟩
  intro n j p τ hn hp _ hm _ hτ
  refine ⟨4*C, h.ready hn hm hτ, ?_⟩
  apply (size_geometric h.dim hc hn hp (h.ratio hn hm)).trans
  have he : (2*C)^j = (1/2:ℝ)^j * (4*C)^j := by
    rw [← mul_pow, show (1/2:ℝ) * (4*C) = 2*C by ring]
  rw [envelope, he]
  calc
    _ ≤ factor C d R * ((1/2:ℝ)^j * ((4*C)^L * gain (4*C) (j+p)^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (absorb hh hL j p)
        (by positivity)) hf.le
    _ = _ := by ring

end

end SteinerMatchings.Scalar
