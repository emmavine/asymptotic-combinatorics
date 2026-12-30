module

public import NearTransversals.Assembly

@[expose] public section

/-! Uniform summation of the sectors with the sharper error for four or more free letters. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {ι : Type*} {n h : ℕ} {C : ℝ}

theorem refined_nonneg (n h : ℕ) : 0 ≤ refinedRate n h := by
  unfold refinedRate
  split <;> positivity

theorem refined_le (hn : 1 ≤ n) (h : ℕ) : refinedRate n h ≤ 1 / Real.sqrt n := by
  unfold refinedRate
  split
  · have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0:ℝ) < n := by linarith
    have hs : Real.sqrt n ≤ (n:ℝ) := (Real.sqrt_le_left hp.le).mpr (by nlinarith)
    exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hp) hs
  · exact le_rfl

theorem refined_error (hn : 1 ≤ n) (hC : 0 < C) (h : ℕ) :
    C / n ≤ C * refinedRate n h := by
  unfold refinedRate
  split
  · rw [mul_one_div]
  · have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0:ℝ) < n := by linarith
    have hs : Real.sqrt n ≤ (n:ℝ) := (Real.sqrt_le_left hp.le).mpr (by nlinarith)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hC.le (Real.sqrt_pos.mpr hp) hs

theorem refined_piece {x : ℝ} (ha : x ≤ C / ((n:ℝ)*Real.sqrt n))
    (hb : 4 ≤ h → x ≤ C/(n:ℝ)^2) : x ≤ C * refinedRate n h / n := by
  rw [refinedRate]
  split
  · exact (hb ‹4 ≤ h›).trans_eq (by ring)
  · exact ha.trans_eq (by ring)

theorem sum_refined (hn : 1 ≤ n) (hC : 0 < C)
    (A : Finset ι) (hcard : A.card ≤ 2*n)
    (total lead : ℝ) (err main : ℂ) (term : ι → ℂ)
    (heq : (total : ℂ) = err + main + ∑ u ∈ A, term u)
    (herr : ‖err‖ ≤ C / n) (hmain : ‖main - (lead : ℂ)‖ ≤ C / n)
    (hterm : ∀ u ∈ A, ‖term u‖ ≤ C * refinedRate n h / n) :
    |total - lead| ≤ 4 * C * refinedRate n h := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hc := refined_error hn hC h
  have hs := refined_nonneg n h
  have hsum : ‖∑ u ∈ A, term u‖ ≤ 2 * C * refinedRate n h := by
    calc
      _ ≤ ∑ u ∈ A, ‖term u‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ A, C * refinedRate n h / n := sum_le_sum hterm
      _ = (A.card : ℝ) * (C * refinedRate n h / n) := by simp
      _ ≤ 2 * n * (C * refinedRate n h / n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by field_simp
  have hh : ((total - lead : ℝ) : ℂ) = err + (main - (lead : ℂ)) + ∑ u ∈ A, term u := by
    rw [Complex.ofReal_sub,heq]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,hh]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (herr.trans hc) (hmain.trans hc))) hsum).trans_eq ?_)
  ring

end

end NearTransversals
