module

public import ArrayPermanents.Extrema.Regime

@[expose] public section

/-! Exclusion of the simple model at exceptional orders and identification near the maximum. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {ε δ D C : ℝ} {E : Finset (Coord d n)} {m B : ℕ}

theorem exp_margin (x : ℝ) (hx : -(1:ℝ) ≤ x) : (1+x)^2 ≤ Real.exp (x+x) := by
  rw [Real.exp_add,← sq]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _

theorem leading_one_lower (d : ℕ) : 9/16 ≤ leading d 1 := by
  rw [leading_one]
  split
  · have hh := exp_margin (-(1:ℝ)/4) (by norm_num)
    rw [show -(1:ℝ)/4 + -(1:ℝ)/4 = -1/2 by ring] at hh
    linarith
  norm_num

theorem leading_two_lower (d : ℕ) : 49/128 ≤ leading d 2 := by
  rw [leading_two]
  split
  · have hh := exp_margin (-(1:ℝ)/8) (by norm_num)
    rw [show -(1:ℝ)/8 + -(1:ℝ)/8 = -1/4 by ring] at hh
    linarith
  norm_num

theorem leading_two_upper (d : ℕ) : leading d 2 ≤ 1/2 := by
  rw [leading_two]
  split
  · linarith [Real.exp_le_one_iff.mpr (by norm_num : -(1:ℝ)/4 ≤ 0)]
  exact le_rfl

theorem leading_cubic : leading 3 1 ≤ 2/3 := by
  rw [leading_one,if_pos rfl,neg_div,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp ((1:ℝ)/2)]

theorem Study.simple (h : Study w a E 1 D ε) : ¬ exceptional d n := by
  apply h.toControl.admissible
  have he := h.pos
  have he' := h.small
  have hl := h.large
  have hu := h.estimate
  unfold Large at hl
  split at hl
  · rename_i h3
    have hh := mul_le_mul_of_nonneg_right
      (show leading d 1 ≤ 2/3 from h3.symm ▸ leading_cubic) h.nonneg
    linarith
  rename_i h3
  rw [leading_one,if_neg h3] at hu
  linarith

theorem Study.double (h : Study w a E 2 D ε) : d = 3 := by
  by_contra hb
  have hl := h.large
  rw [Large,if_neg hb] at hl
  linarith [h.upper,h.pos,leading_two_upper d]

theorem target_simple (hn : ¬ exceptional d n) : target d n = leading d 1 := by
  rw [target,if_neg hn,leading_one]

theorem target_double (hn : exceptional d n) : target d n = leading d 2 := by
  rw [target,if_pos hn,leading_two]

theorem Study.target_bound (h : Study w a E m D ε) :
    value w ≤ target d n + 5*ε := by
  rcases h.cases with rfl | rfl
  · rw [target_simple h.simple]
    exact h.upper
  by_cases hn : exceptional d n
  · rw [target_double hn]
    exact h.upper
  rw [target_simple hn]
  linarith [h.upper,leading_one_lower d,leading_two_upper d]

theorem Study.simple_near (h : Study w a E m D ε) (hl : leading d 1 - ε ≤ value w) :
    m = 1 := by
  rcases h.cases with h' | rfl
  · exact h'
  linarith [h.upper,h.small,leading_one_lower d,leading_two_upper d]

theorem Study.double_near (h : Study w a E m D ε) (hn : exceptional d n) :
    m = 2 := by
  rcases h.cases with rfl | h'
  · exact False.elim (h.simple hn)
  exact h'

theorem simple_large (he : ε ≤ 1/10000) (hl : leading d 1 - ε ≤ value w) :
    Large w (10*ε) := by
  unfold Large
  split <;> linarith [leading_one_lower d]

theorem double_large {w : Weights 3 n} (he : ε ≤ 1/10000)
    (hl : leading 3 2 - ε ≤ value w) : Large w (10*ε) := by
  rw [Large,if_pos rfl]
  linarith [leading_two_lower 3]

end

end ArrayPermanents.Extrema
