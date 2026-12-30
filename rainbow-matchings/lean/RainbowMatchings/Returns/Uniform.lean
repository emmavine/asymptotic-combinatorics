module

public import RainbowMatchings.Returns.Bounds
public import RainbowMatchings.Returns.Weights

@[expose] public section

/-! Uniform bounds at all fixed orders for the marked packing sums. -/

namespace RainbowMatchings.Returns

open Finset Local
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {H j k : ℕ}

lemma window_next (hw : window n (j+1) k) {l : ℕ} (h : l ≤ k+2) :
    window n j l := by
  unfold window at *
  omega

lemma empty_bound (hn : 100000000000*(H+1) ≤ n) (hf : Factorization s χ)
    (hw : window n j 0) : |b s χ j| ≤ scale j := by
  have he := (in_window (show 100000000000 ≤ n by omega) hf j).x ∅ hw
  simpa [X_empty, budget, cost, gx] using he

/-- The order-independent empty row lets the prefactor remain fixed as the cap grows. -/
theorem full_bound (hn : 100000000000*(H+1) ≤ n) (hf : Factorization s χ) (j : ℕ) :
    ∀ d S, window n j (marks d S) → |full s χ j d S| ≤ allowance H n j (marks d S) := by
  induction j with
  | zero =>
    intro d S _
    rw [full_zero, unitVec]
    split
    · rename_i h
      rw [h, allowance_zero]
      simp [scale]
    · rw [abs_zero]
      exact allowance_nonneg _ _ _ _
  | succ j ih =>
    intro d S hw
    by_cases hk : marks d S = 0
    · rw [hk] at hw ⊢
      rw [allowance_zero]
      cases d with
      | none =>
        have hS : S = ∅ := card_eq_zero.mp hk
        rw [hS, full, X_empty]
        exact empty_bound hn hf hw
      | some c => simp [marks] at hk
    have hn' : 4 ≤ n := by omega
    rw [show full s χ (j+1) d S = step s χ (full s χ j) d S by
      rw [step_full hn' hf, marked, if_neg hk]]
    refine le_trans ?_ (allowance_pay hn j (by unfold window at hw; omega))
    apply step_bound hn' hf
    · exact mul_nonneg (by norm_num) (allowance_nonneg _ _ _ _)
    · exact mul_nonneg (hitFactor_nonneg _ _ _) (allowance_nonneg _ _ _ _)
    constructor
    · intro d' T h₁ h₂
      exact (ih d' T (window_next hw h₂)).trans (miss_allowance hn j h₁)
    · intro d' T h₁ h₂
      exact (ih d' T (window_next hw h₂)).trans (hit_allowance hn j h₁)

lemma b_bound (hn : 100000000000*(H+1) ≤ n) (hf : Factorization s χ)
    (hw : window n j 0) : |b s χ j| ≤ major H * (1/16:ℝ)^j := by
  have hb := allowance_small (H := H) (k := 0) (show 4 ≤ n by omega) j (Nat.zero_le _)
  rw [allowance_zero, pow_zero, div_one] at hb
  exact (empty_bound hn hf hw).trans hb

lemma marked_bound (hn : 100000000000*(H+1) ≤ n) (hf : Factorization s χ)
    (d : Option (Fin n)) (S : VSet n) (hw : window n j (marks d S))
    (r : ℕ) (hr : r ≤ H) (ht : 4*r ≤ marks d S + 4) :
    |marked s χ j d S| ≤ major H * (1/16:ℝ)^j / (n:ℝ)^r := by
  rw [marked]
  split
  · rw [abs_zero]
    have hm : 0 ≤ major H := le_trans zero_le_one (major_ge H)
    positivity
  · refine (full_bound hn hf j d S hw).trans (allowance_small (by omega) j ?_)
    unfold expo
    omega

end

end RainbowMatchings.Returns
