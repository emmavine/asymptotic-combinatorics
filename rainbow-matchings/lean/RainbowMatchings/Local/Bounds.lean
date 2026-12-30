module

public import RainbowMatchings.Local.Packing

@[expose] public section

/-! Weighted sums and the cost of hitting a marked set. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

lemma abs_pair_sum (f : Fin n → Fin n → ℝ) :
    |∑ x, ∑ y, f x y| ≤ ∑ x, ∑ y, |f x y| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)

lemma abs_triple_sum (f : Fin n → Fin n → Fin n → ℝ) :
    |∑ x, ∑ y, ∑ z, f x y z| ≤ ∑ x, ∑ y, ∑ z, |f x y z| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_pair_sum _)

lemma weighted_pair (t f : Fin n → Fin n → ℝ) {M B : ℝ} (hB : 0 ≤ B)
    (ht : ∑ u, ∑ v, |t u v| ≤ M)
    (hf : ∀ u v, t u v ≠ 0 → |f u v| ≤ B) :
    |∑ u, ∑ v, t u v * f u v| ≤ M * B := by
  apply (abs_pair_sum _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hB)
  simp only [sum_mul]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases h : t u v = 0
  · simp [h]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf u v h) (abs_nonneg _)

lemma weighted_triple (t f : Fin n → Fin n → Fin n → ℝ) {M B : ℝ} (hB : 0 ≤ B)
    (ht : ∑ u, ∑ v, ∑ c, |t u v c| ≤ M)
    (hf : ∀ u v c, t u v c ≠ 0 → |f u v c| ≤ B) :
    |∑ u, ∑ v, ∑ c, t u v c * f u v c| ≤ M * B := by
  apply (abs_triple_sum _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hB)
  simp only [sum_mul]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun c _ => ?_
  by_cases h : t u v c = 0
  · simp [h]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf u v c h) (abs_nonneg _)

lemma marked_mass (t : Fin n → Fin n → ℝ) (S : VSet n)
    (ht : ∀ u, ∑ v, |t u v| ≤ 2 / n) :
    ∑ u, ∑ v, |t u v| * (if u ∈ S then (1:ℝ) else 0) ≤ S.card * (2 / (n:ℝ)) := by
  simp only [mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_mem,
    univ_inter]
  calc
    _ ≤ ∑ _u ∈ S, 2 / (n:ℝ) := sum_le_sum fun u _ => ht u
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- For at most two rows of indices, the loss from touching S is at most 4|S|/n. -/
lemma with_hits (t f : Fin n → Fin n → ℝ) (S : VSet n)
    (ht : ∀ u, ∑ v, |t u v| ≤ 2 / n) (ht' : ∀ v, ∑ u, |t u v| ≤ 2 / n)
    {U W : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hf : ∀ u v, t u v ≠ 0 → u ∉ S → v ∉ S → |f u v| ≤ U)
    (hg : ∀ u v, t u v ≠ 0 → u ∈ S ∨ v ∈ S → |f u v| ≤ W) :
    |∑ u, ∑ v, t u v * f u v| ≤ 2 * U + (4 * S.card / (n:ℝ)) * W := by
  let I (u : Fin n) : ℝ := if u ∈ S then 1 else 0
  have hm : ∑ u, ∑ v, |t u v| ≤ 2 := by
    calc
      _ ≤ ∑ _u : Fin n, 2 / (n:ℝ) := sum_le_sum fun u _ => ht u
      _ ≤ 2 := by
        simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
        by_cases hn : (n:ℝ) = 0
        · simp [hn]
        · apply le_of_eq; field_simp
  have hs : ∑ u, ∑ v, |t u v| * I u ≤ S.card * (2 / (n:ℝ)) := marked_mass t S ht
  have htS : ∑ u, ∑ v, |t u v| * I v ≤ S.card * (2 / (n:ℝ)) := by
    rw [sum_comm]
    exact marked_mass (fun v u => t u v) S ht'
  calc
    _ ≤ ∑ u, ∑ v, (|t u v| * U + (|t u v| * I u + |t u v| * I v) * W) := by
      apply (abs_pair_sum _).trans
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      by_cases h : t u v = 0
      · simp [h]
      rw [abs_mul, ← mul_add, mul_assoc, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp only [I, hu, hv, if_true]
        linarith [hg u v h (.inl hu)]
      · simp only [I, hu, hv, if_true, if_false]
        linarith [hg u v h (.inl hu)]
      · simp only [I, hu, hv, if_true, if_false]
        linarith [hg u v h (.inr hv)]
      · simpa [I, hu, hv] using hf u v h hu hv
    _ ≤ _ := by
      simp only [sum_add_distrib, ← sum_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right hm hU) ?_
      apply mul_le_mul_of_nonneg_right _ hW
      simp only [← sum_mul] at hs
      refine (add_le_add hs htS).trans_eq ?_
      ring

lemma t_ne {x y c : Fin n} (ht : t s χ x y c ≠ 0) : x ≠ y ∧ c ≠ s :=
  ⟨fun he => ht (by rw [he,t_diag]), fun he => ht (by rw [he,t_extra])⟩

end

end RainbowMatchings.Local
