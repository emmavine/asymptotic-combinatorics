module

public import LargeDegrees.Final
public import MixedDegree.CorollaryC

@[expose] public section

/-!
# Corollary B (`cor:HM` of the article): the conjecture of Hasheminezhad and McKay for the lists of theorem A

Fix `Δ`, a function `ω` with `1 ≤ ω(N) = o(log N)`, and a sequence `τ_N → 0`. Uniformly over the admissible lists with
`r ≤ τ_N N` that satisfy condition (a) or (b) of theorem A: `R(d) = (1 + o(1)) Φ(d)`.
-/

namespace LargeDegrees

open Finset Filter Topology BoundedDegree

/-- **Corollary B.** -/
theorem corollaryB : CorollaryB := by
  intro Δ ω hω τ hτ ε hε
  set η : ℝ := min ε 1 / 8 with hηdef
  have η0 : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have η1 : η ≤ 1 / 8 := by have := min_le_right ε 1; rw [hηdef]; linarith
  have ηε : 8 * η ≤ ε := by have := min_le_left ε 1; rw [hηdef]; linarith
  obtain ⟨N₁, h1⟩ := theoremA Δ ω hω η η0
  obtain ⟨N₂, h2⟩ := eventually_atTop.1 (hτ.eventually (ge_mem_nhds η0))
  refine ⟨max (max N₁ N₂) 1, fun N hN r d hd hr hc => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have NR : (0 : ℝ) < N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have q := h1 N hN1 r d hd hc
  have rN : (r : ℝ) / N ≤ η := by
    rw [div_le_iff₀ NR]
    exact hr.trans (mul_le_mul_of_nonneg_right (h2 N hN2) NR.le)
  have rN0 : 0 ≤ (r : ℝ) / N := by positivity
  obtain ⟨lo, hi⟩ := MixedDegree.uu_sum_bounds N (d := d) hd.pos
  set t : ℝ := (∑ i, uu (d i)) / N with ht
  have tη : |t| ≤ η := by rw [abs_le]; constructor <;> linarith
  have e := Real.abs_exp_sub_one_le (tη.trans (by linarith))
  have e' : |Real.exp t - 1| ≤ 2 * η := e.trans (by linarith)
  rw [MixedDegree.ratio_Phi, ← ht]
  set x := (numFact N d : ℝ) / mainTerm N d with hx
  have id : x * Real.exp t - 1 = (x - 1) * Real.exp t + (Real.exp t - 1) := by ring
  have E : Real.exp t ≤ 1 + 2 * η := by linarith [(abs_le.1 e').2]
  rw [id]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos t)]
  have m := mul_le_mul q E (Real.exp_pos t).le η0.le
  have s : η * (1 + 2 * η) ≤ η * 2 := mul_le_mul_of_nonneg_left (by linarith) η0.le
  linarith

end LargeDegrees
