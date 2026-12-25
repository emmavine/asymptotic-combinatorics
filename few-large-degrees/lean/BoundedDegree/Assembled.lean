module

public import BoundedDegree.Blocks.Reduction
public import BoundedDegree.Skeleton

@[expose] public section

/-!
# Theorem A from three ingredients, and the range `s ≤ 4b` of `RegularCount`
-/

namespace BoundedDegree

open Finset Filter
open scoped Classical

/-- Theorem A, `SmallLists` being proved and `BlockEstimate` reduced to the second moments. -/
theorem theoremA_of_three (hR : RegularCount) (hB : BlockSecondMoment) (hL : LocalEstimate) : TheoremA :=
  theoremA_of_ingredients hR Small.smallLists (blockEstimate_of_secondMoment hB) hL

/-- `RegularCount` in the range `s ≤ 4 b` (no mixed degrees needed: one colour of degree `s`). -/
theorem regularCount_small : ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : ℕ, 1 ≤ s → s ≤ 4 * bN N →
    Even (N * s) → |((regs N s).card : ℝ) / Bf N (N - 1) s - 1| ≤ ε := by
  intro ε hε
  obtain ⟨N₀, h⟩ := eventually_atTop.1
    (Small.eventually_small (min (ε / 2) 1) (lt_min (by positivity) one_pos))
  refine ⟨N₀, fun N hN s hs hsb heven => ?_⟩
  obtain ⟨h4, hsm⟩ := h N hN
  obtain ⟨hbig, herr⟩ := hsm s hsb
  have hsum : (∑ _i : Fin 1, s : ℕ) = s := by simp
  obtain ⟨hpos, hlog⟩ := Small.lists_estimate (N := N) (a := cst 1 s) (fun _ => hs) le_rfl (fun _ => heven)
    (by change 168 * (∑ _i : Fin 1, s) ^ 2 ≤ N; rw [hsum]; exact hbig) h4
  have e : (∑ i : Fin 1, cst 1 s i) = s := hsum
  rw [e] at hlog
  have hphi : phiJ N (cst 1 s) univ = 1 := by
    have h1 : sdeg (cst 1 s) univ = s := by unfold sdeg; simp
    unfold phiJ
    rw [h1]
    simp [(W_pos N s).ne']
  rw [hphi, mul_one, ← card_regs_eq_lists] at hlog
  rw [← card_regs_eq_lists] at hpos
  have hL : (0 : ℝ) < (regs N s).card := by exact_mod_cast hpos
  have hB := Bf_pos N (N - 1) s
  have h3 : |Real.log (((regs N s).card : ℝ) / Bf N (N - 1) s)| ≤ min (ε / 2) 1 := by
    rw [Real.log_div hL.ne' hB.ne']
    exact hlog.trans herr
  have h5 := Real.abs_exp_sub_one_le (h3.trans (min_le_right _ _))
  rw [Real.exp_log (div_pos hL hB)] at h5
  have := h3.trans (min_le_left _ _)
  linarith

end BoundedDegree
