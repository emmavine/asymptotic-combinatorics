module

public import Mathlib
public import Decomp.Graphs.Hosts
public import Decomp.Graphs.Transport

@[expose] public section

/-!
# Odd graphs and middle levels: from the criterion to the two theorems

For `k` large, the odd graph (one part) and the graph of the middle levels (two parts) satisfy the hypotheses of the criterion
with `a = 1/4`, `B = 3`, `A = 2`, and a fixed threshold function. Hence `HostCriterion` implies `OddGraphTheorem` and
`MiddleLevelsTheorem`, without any other hypothesis.
-/

namespace Decomp.Graphs

open Finset Realization Commutator

/-- The parameters of the odd graph. -/
lemma params_odd {k : ℕ} (hk : 1 ≤ k) : Params (2 * k + 1) k k := ⟨hk, le_rfl, by omega, by omega⟩

/-- The degree `k + 1` is at most `w ^ 2`. -/
lemma degree_odd {k w : ℕ} (hk : 1 ≤ k) (hw : IsScale w (2 * k + 1) k) (h3 : 3 ≤ w) :
    (johnsonDegree (2 * k + 1) k k : ℝ) ≤ (w : ℝ) ^ (2 : ℝ) := by
  have h1 := hw.k_le (params_odd hk)
  have e : (w : ℝ) ^ (2 : ℝ) = (w : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (w : ℝ) 2
  rw [e, johnsonDegree_odd]
  exact_mod_cast (show k + 1 ≤ w ^ 2 by nlinarith)

/-- The level of the subsets of size `i` in the middle levels. -/
def level (k i : ℕ) : Finset {A : Finset (Fin (2 * k + 1)) // A.card = k ∨ A.card = k + 1} := univ.filter fun A => A.1.card = i

lemma img_side {k : ℕ} (hk : 0 < k) :
    img (middleLevelsIso hk) (side (2 * k + 1) k false) = level k k ∧
      img (middleLevelsIso hk) (side (2 * k + 1) k true) = level k (k + 1) := by
  have h0 : ∀ x : Subsets (2 * k + 1) k, (middleLevelsIso hk (x, false)).1 = x.1 := fun x => rfl
  have h1 : ∀ x : Subsets (2 * k + 1) k, (middleLevelsIso hk (x, true)).1 = x.1ᶜ := fun x => rfl
  have h2 : ∀ x : Subsets (2 * k + 1) k, x.1ᶜ.card = k + 1 := fun x => by
    rw [card_compl, Fintype.card_fin, x.2]; omega
  constructor <;> ext y <;> obtain ⟨⟨x, b⟩, rfl⟩ := (middleLevelsIso hk).surjective y <;>
    rw [mem_img, mem_side, level, mem_filter] <;> cases b
  · simp [h0, x.2]
  · simp [h1, h2]
  · simp [h0, x.2]
  · simp [h1, h2]

/-- **The odd graphs satisfy the hypotheses of the criterion** (one part), with fixed exponents and thresholds. -/
theorem oddGraph_host (ρ : ℝ) : ∃ nn : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀,
    IsHost (1 / 4) 3 2 nn (scale (Subsets (2 * k + 1) k)) (oddGraph k) (k + 1) univ univ ∧
      ∃ ν, PatternLaw (1 / 4) 2 ρ (scale (Subsets (2 * k + 1) k)) (oddGraph k) (k + 1) univ univ ν := by
  obtain ⟨nn, v₀, H⟩ := johnson_hosts (show (1 : ℝ) ≤ 2 by norm_num) ρ
  refine ⟨nn, v₀ + ⌈Real.exp (3 : ℕ)⌉₊ + 1, fun k hk => ?_⟩
  have h := params_odd (show 1 ≤ k by omega)
  have hsc := isScale_one h
  have := (H (2 * k + 1) (by omega) k k h).1 (degree_odd (by omega) hsc (hsc.large h (by omega)))
  rwa [johnsonDegree_odd, ← oddGraph_eq_johnson] at this

/-- **The middle levels satisfy the hypotheses of the criterion** (two parts, the levels `k` and `k + 1`), with fixed exponents
and thresholds. -/
theorem middleLevels_host (ρ : ℝ) : ∃ nn : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀,
    IsHost (1 / 4) 3 2 nn (scale {A : Finset (Fin (2 * k + 1)) // A.card = k ∨ A.card = k + 1}) (middleLevels k) (k + 1)
        (level k k) (level k (k + 1)) ∧
      ∃ ν, PatternLaw (1 / 4) 2 ρ (scale {A : Finset (Fin (2 * k + 1)) // A.card = k ∨ A.card = k + 1}) (middleLevels k)
        (k + 1) (level k k) (level k (k + 1)) ν := by
  obtain ⟨nn, v₀, H⟩ := johnson_hosts (show (1 : ℝ) ≤ 2 by norm_num) ρ
  refine ⟨nn, v₀ + ⌈Real.exp (3 : ℕ)⌉₊ + 1, fun k hk => ?_⟩
  have hk0 : 0 < k := by omega
  have h := params_odd hk0
  have hsc := isScale_two h
  obtain ⟨h1, ν, h2⟩ := (H (2 * k + 1) (by omega) k k h).2 (degree_odd (by omega) hsc (hsc.large h (by omega)))
  rw [johnsonDegree_odd, ← oddGraph_eq_johnson, scale_iso (middleLevelsIso hk0).toEquiv] at h1 h2
  have h3 := isHost_iso (middleLevelsIso hk0) h1
  have h4 := patternLaw_iso (middleLevelsIso hk0) h2
  rw [(img_side hk0).1, (img_side hk0).2] at h3 h4
  exact ⟨h3, _, h4⟩

/-- **The criterion implies the theorem on the odd graphs.** -/
theorem oddGraphTheorem (hc : HostCriterion) : OddGraphTheorem := by
  obtain ⟨nn, k₀, H⟩ := oddGraph_host 1
  obtain ⟨N₀, hN⟩ := hc (1 / 4) 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos nn
  refine ⟨k₀ + N₀ + 1, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := H k (by omega)
  refine hN _ _ _ _ _ ?_ h1 h2
  rw [card_subsets]
  exact (show N₀ ≤ 2 * k + 1 by omega).trans (params_odd (by omega)).v_le_choose

/-- **The criterion implies the theorem on the middle levels.** -/
theorem middleLevelsTheorem (hc : HostCriterion) : MiddleLevelsTheorem := by
  obtain ⟨nn, k₀, H⟩ := middleLevels_host 1
  obtain ⟨N₀, hN⟩ := hc (1 / 4) 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos nn
  refine ⟨k₀ + N₀ + 1, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := H k (by omega)
  refine hN _ _ _ _ _ ?_ h1 h2
  rw [← Fintype.card_congr (middleLevelsIso (show 0 < k by omega)).toEquiv, Fintype.card_prod, card_subsets,
    Fintype.card_bool]
  have := (params_odd (show 1 ≤ k by omega)).v_le_choose
  omega

end Decomp.Graphs
