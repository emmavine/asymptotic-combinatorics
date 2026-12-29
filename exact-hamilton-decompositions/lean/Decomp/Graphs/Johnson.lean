module

public import Mathlib
public import Decomp.Graphs.Hosts

@[expose] public section

/-!
# The generalized Johnson graphs of polynomial degree

`johnson_polynomial` treats the parameters with `d ≤ w ^ A`, for any fixed `A`. The rest is `JohnsonLargeDegree A`: the parameters
with `d > w ^ A`, for some `A` which may be chosen as large as wanted. A concrete family of polynomial degree is given by
`min (s, v - k - s) ≤ m` and `v ≤ k ^ c`.
-/

namespace Decomp.Graphs

open Finset

/-- The remaining part of `JohnsonTheorem`: the degree is larger than `w ^ A`. It is proved in `Decomp/Large/Main.lean`, for some `A`. -/
def JohnsonLargeDegree (A : ℝ) : Prop :=
  ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, 1 ≤ s → s ≤ k → 2 * k ≤ v → ¬ (v = 2 * k ∧ s = k) →
    (scale (Subsets v k) : ℝ) ^ A < johnsonDegree v k s →
      HasExactDecomposition (johnson v k s) (johnsonDegree v k s) ∧
        HasExactDecomposition (doubleCover (johnson v k s)) (johnsonDegree v k s)

/-- The criterion and the case of large degree, for one exponent, give the Johnson theorem. -/
theorem johnsonTheorem_of_large (hc : HostCriterion) {A : ℝ} (hA : JohnsonLargeDegree A) : JohnsonTheorem := by
  obtain ⟨v₁, h1⟩ := johnson_polynomial hc A
  obtain ⟨v₂, h2⟩ := hA
  refine ⟨max v₁ v₂, fun v hv k s a b c d => ?_⟩
  rcases le_or_gt (johnsonDegree v k s : ℝ) ((scale (Subsets v k) : ℝ) ^ A) with h | h
  · exact h1 v ((le_max_left _ _).trans hv) k s a b c d h
  · exact h2 v ((le_max_right _ _).trans hv) k s a b c d h

/-- When `s` or `v - k - s` is at most `m`, the degree is at most `v ^ (2 m)`. -/
lemma Params.degree_le {v k s m : ℕ} (h : Params v k s) (hm : min s (v - k - s) ≤ m) : johnsonDegree v k s ≤ v ^ (2 * m) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hv : 0 < v := by omega
  rw [two_mul, pow_add]
  rcases min_le_iff.1 hm with h | h
  · refine Nat.mul_le_mul ((Nat.choose_le_pow k s).trans ?_) ((Nat.choose_le_pow (v - k) s).trans ?_)
    · exact (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right hv h)
    · exact (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right hv h)
  · rw [johnsonDegree, ← Nat.choose_symm h2, ← Nat.choose_symm (show s ≤ v - k by omega)]
    refine Nat.mul_le_mul ((Nat.choose_le_pow k _).trans ?_) ((Nat.choose_le_pow (v - k) _).trans ?_)
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hv (by omega))
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hv h)

/-- **Johnson graphs with `min (s, v - k - s)` bounded and `v` polynomial in `k`**, and their double covers. -/
theorem johnson_bounded (hc : HostCriterion) (m c : ℕ) : ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, 1 ≤ s → s ≤ k → 2 * k ≤ v →
    ¬ (v = 2 * k ∧ s = k) → min s (v - k - s) ≤ m → v ≤ k ^ c →
      HasExactDecomposition (johnson v k s) (johnsonDegree v k s) ∧
        HasExactDecomposition (doubleCover (johnson v k s)) (johnsonDegree v k s) := by
  obtain ⟨v₀, H⟩ := johnson_polynomial hc ((2 * (c * (2 * m)) : ℕ) : ℝ)
  refine ⟨max v₀ ⌈Real.exp (2 : ℕ)⌉₊, fun v hv k s h1 h2 h3 h4 hm hvk => ?_⟩
  have h : Params v k s := ⟨h1, h2, h3, by omega⟩
  have hsc := isScale_one h
  have hw := hsc.large h ((le_max_right _ _).trans hv)
  refine H v ((le_max_left _ _).trans hv) k s h1 h2 h3 h4 ?_
  rw [Real.rpow_natCast]
  have h5 : k ≤ scale (Subsets v k) ^ 2 := (hsc.k_le h).trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hw)
  have h6 : johnsonDegree v k s ≤ scale (Subsets v k) ^ (2 * (c * (2 * m))) := by
    calc johnsonDegree v k s ≤ v ^ (2 * m) := h.degree_le hm
      _ ≤ (k ^ c) ^ (2 * m) := Nat.pow_le_pow_left hvk _
      _ = k ^ (c * (2 * m)) := (pow_mul _ _ _).symm
      _ ≤ (scale (Subsets v k) ^ 2) ^ (c * (2 * m)) := Nat.pow_le_pow_left h5 _
      _ = _ := (pow_mul _ _ _).symm
  exact_mod_cast h6

end Decomp.Graphs
