module

public import Groups.Final.PartialUpper
public import Groups.Labels.Asym

/-!
# The number of partitions into `n + 2` partial transversals
-/

@[expose] public section

namespace Groups.PartialProof

open Finset Filter
open scoped Classical

/-- If the product of all elements is not trivial in the abelianization: the estimate for the partitions into `n + 2` partial
transversals follows from the one for completions with `K = 2`. -/
theorem estimate_two {c C : ℝ} {n₀ : ℕ} (hc : 0 < c)
    (h : ∀ (G : Type) [Group G] [Fintype G] (E : Finset (G × G)) (U : Fin (Fintype.card G) → Finset (Name G)), n₀ ≤ Fintype.card G →
      Gaps 2 (fun x y : G => x * y) E U → (∀ i, ProdBalanced (U i)) →
        EstimateN c C (Fintype.card G) (numCompletions (fun x y : G => x * y) E U)) :
    ∃ C' : ℝ, ∃ n₁ : ℕ, ∀ (G : Type) [Group G] [Fintype G], n₁ ≤ Fintype.card G → ∏ g : G, Abelianization.of g ≠ 1 →
      EstimateN (min c (1 / 4)) C' (Fintype.card G) (numPartial (fun x y : G => x * y) (Fintype.card G + 2)) := by
  obtain ⟨Cu, up⟩ := UpperProof.upperNames 2
  obtain ⟨m₁, z₁⟩ := ChromaticProof.ne_zero_of_estimate c C hc
  obtain ⟨m₂, z₂⟩ := eventually_atTop.1 (Labels.log_pow_mul_le 16 1 (show (1 : ℝ) < 2 - 1 / 4 by norm_num))
  refine ⟨|C| + |Cu| + 1, max (max n₀ m₁) (max m₂ 2), fun G _ _ hn ne => ?_⟩
  have g0 : n₀ ≤ Fintype.card G := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have g1 : m₁ ≤ Fintype.card G := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have g2 : m₂ ≤ Fintype.card G := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have g3 : 2 ≤ Fintype.card G := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨E, U, gaps, bal, last, hs⟩ := ChromaticProof.split (G := G)
  have est := h G E U g0 gaps bal
  have low := low hs
  have bridge : (cols (fun x y : G => x * y) (Fin (Fintype.card G) ⊕ Fin 2)).card =
      (cols (fun x y : G => x * y) (Fin (Fintype.card G + 2))).card := cols_congr _ finSumFinEquiv
  have le₁ := part_le (fun x y : G => x * y) (Fintype.card G + 2)
  have le₂ := cols_le (fun x y : G => x * y) (Fintype.card G + 2) (no_empty ne)
  have Kpos := Nat.pos_of_ne_zero (z₁ _ g1 _ est)
  have upper := cols_upper (L := fun x y : G => x * y) (fun x => (Equiv.mulLeft x).bijective) (fun y => (Equiv.mulRight y).bijective)
    up rfl ⟨0, by omega⟩ (Kpos.trans_le low)
  rw [bridge] at low upper
  have small := z₂ _ g2
  -- the numbers
  generalize numCompletions (fun x y : G => x * y) E U = NK at *
  generalize (cols (fun x y : G => x * y) (Fin (Fintype.card G + 2))).card = NC at *
  generalize numPartial (fun x y : G => x * y) (Fintype.card G + 2) = NU at *
  generalize Fintype.card G = n at *
  have NC0 : 0 < NC := Kpos.trans_le low
  have NU0 : 0 < NU := by
    by_contra q
    have : NU = 0 := by omega
    rw [this, mul_zero] at le₂; omega
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast g3
  have np : (0 : ℝ) < n := by linarith
  have n1 : (1 : ℝ) ≤ n := by linarith
  have L0 : 0 ≤ Real.log n := Real.log_nonneg n1
  rw [pow_one, Real.rpow_one] at small
  have log1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
    refine (Real.log_le_log (by positivity) (show (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 by nlinarith)).trans (le_of_eq ?_)
    rw [Real.log_pow]; norm_num
  have log2 : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log n := by
    refine (Real.log_le_log (by positivity) (show (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 by nlinarith)).trans (le_of_eq ?_)
    rw [Real.log_pow]; norm_num
  have nL : 0 ≤ (n : ℝ) * Real.log n := by positivity
  have s1 : 8 * (n : ℝ) * Real.log (n + 1) ≤ (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by
    have := mul_le_mul_of_nonneg_left log1 (show 0 ≤ 8 * (n : ℝ) by positivity)
    linarith
  have s2 : ((n : ℝ) + 2) * Real.log (n + 2) ≤ (n : ℝ) ^ (2 - 1 / 4 : ℝ) := by
    have := mul_le_mul (show (n : ℝ) + 2 ≤ 2 * n by linarith) log2 (Real.log_nonneg (by linarith)) (by positivity)
    linarith
  have a1 : Real.log NU ≤ Real.log NC := Real.log_le_log (by exact_mod_cast NU0) (by exact_mod_cast le₁)
  have a2 : Real.log NC ≤ ((n : ℝ) + 2) * Real.log (n + 2) + Real.log NU := by
    have e : (NC : ℝ) ≤ ((n : ℝ) + 2) ^ (n + 2) * NU := by exact_mod_cast le₂
    have l := Real.log_le_log (by exact_mod_cast NC0) e
    rw [Real.log_mul (by positivity) (by exact_mod_cast NU0.ne'), Real.log_pow] at l
    push_cast at l
    exact l
  have a3 : Real.log NK ≤ Real.log NC := Real.log_le_log (by exact_mod_cast Kpos) (by exact_mod_cast low)
  unfold EstimateN at est ⊢
  have a4 := (abs_le.1 est).1
  have p1 : (n : ℝ) ^ (2 - c) ≤ (n : ℝ) ^ (2 - min c (1 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le n1 (by linarith [min_le_left c (1 / 4)])
  have p2 : (n : ℝ) ^ (2 - 1 / 4 : ℝ) ≤ (n : ℝ) ^ (2 - min c (1 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le n1 (by linarith [min_le_right c (1 / 4)])
  have b1 : C * (n : ℝ) ^ (2 - c) ≤ |C| * (n : ℝ) ^ (2 - min c (1 / 4)) :=
    mul_le_mul (le_abs_self C) p1 (Real.rpow_nonneg np.le _) (abs_nonneg _)
  have b2 : Cu * (n : ℝ) ^ (2 - 1 / 4 : ℝ) ≤ |Cu| * (n : ℝ) ^ (2 - min c (1 / 4)) :=
    mul_le_mul (le_abs_self Cu) p2 (Real.rpow_nonneg np.le _) (abs_nonneg _)
  have x0 : 0 ≤ (n : ℝ) ^ (2 - min c (1 / 4)) := Real.rpow_nonneg np.le _
  have c1 : 0 ≤ |C| * (n : ℝ) ^ (2 - min c (1 / 4)) := mul_nonneg (abs_nonneg _) x0
  have c2 : 0 ≤ |Cu| * (n : ℝ) ^ (2 - min c (1 / 4)) := mul_nonneg (abs_nonneg _) x0
  rw [add_mul, add_mul, one_mul, abs_le]
  constructor <;> linarith

end Groups.PartialProof
