module

public import PositivePermanents.Mixture.Approximation
public import PositivePermanents.Mixture.Curve

@[expose] public section

/-! The exact mixture formula and both profiles with a common constant. -/

namespace PositivePermanents.Mixture

open Finset ArrayPermanents
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {w : Weights d n} {ρ : ℝ}

/-- The two centering terms differ from the average by controlled amounts.
In dimension at least four both differences vanish identically. -/
theorem centers (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    |average w ρ - (1-ρ^n)*multiplier (mix w ρ)| ≤
        2*(1-ρ^n)/Real.sqrt ((n:ℝ)^(d-2)) ∧
    |average w ρ - (curve w ρ - ρ^n*multiplier w)| ≤
        2*(1-ρ^n)/Real.sqrt ((n:ℝ)^(d-2)) := by
  by_cases he : d = 3
  · subst d
    rw [show 3-2 = (1:ℕ) by decide,pow_one]
    have hc : |average w ρ - (1-ρ^n)*curve w ρ| ≤ (1-ρ^n)/Real.sqrt n :=
      curve_average hn hw hρ hr
    have hu (x : ℝ) (hx : |(1-ρ^n)*curve w ρ-x| ≤ (1-ρ^n)/Real.sqrt n) :
        |average w ρ - x| ≤ 2*(1-ρ^n)/Real.sqrt n :=
      (abs_sub_le _ _ _).trans ((add_le_add hc hx).trans_eq (by ring))
    exact ⟨hu _ (shift_first (by decide) hn hw hρ hr),
      hu _ (shift_second (by decide) hn hw hρ hr)⟩
  have hh : 0 ≤ 1-ρ^n := sub_nonneg.mpr (pow_le_one₀ hρ hr)
  have hc : 0 ≤ 2*(1-ρ^n)/Real.sqrt ((n:ℝ)^(d-2)) := by positivity
  simpa only [average,curve,multiplier,if_neg he,mul_one,binomial_partial,sub_self,abs_zero]
    using And.intro hc hc

theorem exact_mixture (hd : 3 ≤ d) : Exact d :=
  fun _ w ρ => partial_identity (by omega) w ρ le_rfl

theorem profiles (hd : 3 ≤ d) : Profiles d := by
  obtain ⟨C,hC,N,hN,h⟩ := partial_curves hd
  refine ⟨C+2,by positivity,N,hN,?_⟩
  intro n hn w hw ρ hρ hr
  have hn' : 0 < n := by omega
  have hu := average_error (by omega : 0 < d) hρ hr (h n hn w hw)
  obtain ⟨h₁,h₂⟩ := centers hd hn' hw hρ hr
  have ht (x : ℝ) (hx : |average w ρ - x| ≤ 2*(1-ρ^n)/Real.sqrt ((n:ℝ)^(d-2))) :
      |normalized (mix w ρ) n - ρ^n*normalized w n - x| ≤
        (C+2)*(1-ρ^n)/Real.sqrt ((n:ℝ)^(d-2)) :=
    (abs_sub_le _ _ _).trans ((add_le_add hu hx).trans_eq (by ring))
  refine ⟨ht _ h₁,?_⟩
  rw [show normalized (mix w ρ) n - ρ^n*normalized w n - curve w ρ + ρ^n*multiplier w =
      normalized (mix w ρ) n - ρ^n*normalized w n - (curve w ρ - ρ^n*multiplier w) by ring]
  exact ht _ h₂

end

end PositivePermanents.Mixture
