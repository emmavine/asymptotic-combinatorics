module

public import SteinerMatchings.Series.Reduction
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! Summability of the envelope and explicit thresholds on the finite exceptional set. -/

namespace SteinerMatchings.Series

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Directions Rows
open Real

variable {d n r k j : ℕ} {B e K δ : ℝ} {S : Finset ℕ}
variable {w : Laws.Table (r+2) n} {v : Vec (Fin n)}

theorem summable_major (d : ℕ) (B : ℝ) : Summable (major d B) := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  exact (hg.mul_left B).add (Real.summable_pow_div_factorial (d.choose 2))

theorem exponential_small {A z : ℝ} (hd : 4 ≤ d) (he : 0 < e)
    (hz : 8*(d:ℝ)*(A/(e/2)) < z) :
    A * exp (-z/(8*d)) ≤ e/2 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he' : 0 < e/2 := by positivity
  have hh : A/(e/2) ≤ z/(8*d) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hz.le
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm, ← div_le_iff₀ he']
  exact hh.trans (by linarith [Real.add_one_le_exp (z/(8*d))])

theorem selection : Selection := by
  intro d B e hd hB he
  have hp : 0 < e/2 := by positivity
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp (summable_major d B) (e/2) hp
  let A := ∑ j ∈ S, major d B j
  have ha : 0 ≤ A := sum_nonneg fun j _ => major_nonneg d hB j
  let δ := (e/2)/(S.card+1:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨S,8*d*(A/(e/2)),δ,by positivity,hδ,?_,?_,?_⟩
  · intro T ht
    have hh := hS T ht
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh.le
  · calc
      _ ≤ ((S.card:ℝ)+1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  · intro z hz
    exact exponential_small hd he hz

end

end SteinerMatchings.Series
