module

public import Decomp.Count.Lower
public import Decomp.Count.Upper
public import Decomp.Graphs.Main

@[expose] public section

/-!
# The count: the criterion, the odd graphs, the middle levels, the Johnson graphs

All the theorems are without hypothesis. The verification of the hypotheses of the criterion is the one of `Decomp/Graphs`.
-/

namespace Decomp.Count

open Finset Decomp Decomp.Graphs

/-- **The criterion with the count.** -/
theorem hostCounting : HostCounting := hostCounting_of upperBound lowerBound

/-- **The number of exact Hamilton decompositions of the odd graphs.** -/
theorem oddGraphCounting : OddGraphCounting := by
  intro ε hε
  obtain ⟨nn, k₀, H⟩ := oddGraph_host 1
  obtain ⟨N₀, hN⟩ := hostCounting (1 / 4) 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos nn ε hε
  refine ⟨k₀ + N₀ + 1, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := H k (by omega)
  refine hN _ _ _ _ _ ?_ h1 h2
  rw [card_subsets]
  exact (show N₀ ≤ 2 * k + 1 by omega).trans (params_odd (by omega)).v_le_choose

/-- **The number of exact Hamilton decompositions of the middle levels.** -/
theorem middleLevelsCounting : MiddleLevelsCounting := by
  intro ε hε
  obtain ⟨nn, k₀, H⟩ := middleLevels_host 1
  obtain ⟨N₀, hN⟩ := hostCounting (1 / 4) 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos nn ε hε
  refine ⟨k₀ + N₀ + 1, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := H k (by omega)
  refine hN _ _ _ _ _ ?_ h1 h2
  rw [← Fintype.card_congr (middleLevelsIso (show 0 < k by omega)).toEquiv, Fintype.card_prod, card_subsets, Fintype.card_bool]
  have := (params_odd (show 1 ≤ k by omega)).v_le_choose
  omega

/-- **Generalized Johnson graphs of polynomial degree**, and their bipartite double covers. -/
theorem johnsonCounting (A : ℝ) : JohnsonCounting A := by
  intro ε hε
  have hA : 1 ≤ max A 1 := le_max_right _ _
  obtain ⟨nn, v₀, H⟩ := johnson_hosts hA 1
  obtain ⟨N₀, hN⟩ := hostCounting (1 / 4) 3 (max A 1) 1 (by norm_num) (by norm_num) (by norm_num) hA one_pos nn ε hε
  refine ⟨max (max v₀ N₀) ⌈Real.exp (1 : ℕ)⌉₊, fun v hv k s h1 h2 h3 h4 hd => ?_⟩
  have h : Params v k s := ⟨h1, h2, h3, by omega⟩
  have hv0 : v₀ ≤ v := (le_max_left _ _).trans ((le_max_left _ _).trans hv)
  have hvN : N₀ ≤ v := (le_max_right _ _).trans ((le_max_left _ _).trans hv)
  have hw : 1 ≤ scale (Subsets v k) := (isScale_one h).large h ((le_max_right _ _).trans hv)
  have hw' : (1 : ℝ) ≤ scale (Subsets v k) := by exact_mod_cast hw
  have hd1 : (johnsonDegree v k s : ℝ) ≤ (scale (Subsets v k) : ℝ) ^ max A 1 :=
    hd.trans (Real.rpow_le_rpow_of_exponent_le hw' (le_max_left _ _))
  have hd2 : (johnsonDegree v k s : ℝ) ≤ (scale (Subsets v k × Bool) : ℝ) ^ max A 1 :=
    hd1.trans (Real.rpow_le_rpow (by linarith) (by exact_mod_cast scale_le h) (by linarith))
  have hc1 : v ≤ Fintype.card (Subsets v k) := by rw [card_subsets]; exact h.v_le_choose
  obtain ⟨H1, H2⟩ := H v hv0 k s h
  obtain ⟨a1, a2⟩ := H1 hd1
  obtain ⟨b1, b2⟩ := H2 hd2
  refine ⟨hN _ _ _ _ _ (hvN.trans hc1) a1 a2, hN _ _ _ _ _ (hvN.trans (hc1.trans ?_)) b1 b2⟩
  rw [Fintype.card_prod, Fintype.card_bool]
  omega

/-! ## Explicit forms -/

/-- The estimate for the odd graphs, with `N = C(2k+1, k)` written out. -/
theorem oddGraph_log_count (ε : ℝ) (hε : 0 < ε) : ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < numDec (oddGraph k) (k + 1) ∧
    |Real.log (numDec (oddGraph k) (k + 1)) - (2 * k + 1).choose k * (k + 1) / 2 * (Real.log (k + 1) - 2)| ≤ ε * ((2 * k + 1).choose k * (k + 1)) := by
  obtain ⟨k₀, h⟩ := oddGraphCounting ε hε
  refine ⟨k₀, fun k hk => ?_⟩
  have := h k hk
  rw [CountEstimate, Nat.card_eq_fintype_card, card_subsets] at this
  exact_mod_cast this

/-- The estimate for the middle levels: `N = 2 C(2k+1, k)`. -/
theorem middleLevels_log_count (ε : ℝ) (hε : 0 < ε) : ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < numDec (middleLevels k) (k + 1) ∧
    |Real.log (numDec (middleLevels k) (k + 1)) - (2 * k + 1).choose k * (k + 1) * (Real.log (k + 1) - 2)| ≤
      ε * (2 * (2 * k + 1).choose k * (k + 1)) := by
  obtain ⟨k₀, h⟩ := middleLevelsCounting ε hε
  refine ⟨k₀ + 1, fun k hk => ?_⟩
  have := h k (by omega)
  rw [CountEstimate, Nat.card_eq_fintype_card, ← Fintype.card_congr (middleLevelsIso (show 0 < k by omega)).toEquiv, Fintype.card_prod, card_subsets,
    Fintype.card_bool] at this
  refine ⟨this.1, le_trans (le_of_eq ?_) (this.2.trans (le_of_eq ?_))⟩
  · push_cast; congr 1; ring
  · push_cast; ring

end Decomp.Count
