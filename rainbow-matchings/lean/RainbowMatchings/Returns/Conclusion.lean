module

public import RainbowMatchings.Orders.Input
public import RainbowMatchings.Returns.Powers

@[expose] public section

/-! The first-return estimate with a single constant over the entire coefficient window. -/

namespace RainbowMatchings.Returns

open Finset Local
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- A common majorant, chosen before the dimension and the factorization. -/
def constant (H D K : ℕ) : ℝ := (rate K)^D * major H * 16^D

lemma major_le (H D K : ℕ) : major H ≤ constant H D K := by
  have hm : 0 ≤ major H := le_trans zero_le_one (major_ge H)
  unfold constant
  exact (le_mul_of_one_le_left hm (one_le_pow₀ (rate_ge _))).trans
    (le_mul_of_one_le_right (mul_nonneg (pow_nonneg (rate_nonneg K) _) hm)
      (one_le_pow₀ (by norm_num)))

lemma rate_le (H K : ℕ) {i D : ℕ} (hi : i ≤ D) : (rate K)^i ≤ constant H D K := by
  have hp := rate_nonneg K
  have hm : 0 ≤ major H := le_trans zero_le_one (major_ge H)
  calc
    _ ≤ (rate K)^D := pow_le_pow_right₀ (rate_ge K) hi
    _ ≤ (rate K)^D * major H := le_mul_of_one_le_right (by positivity) (major_ge H)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

lemma shift_bound (D j : ℕ) : (1/16:ℝ)^(j-D) ≤ 16^D * (1/16:ℝ)^j := by
  calc
    _ = (16:ℝ)^D * (1/16:ℝ)^(D+(j-D)) := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)

lemma index_window {K j k : ℕ} (hn : 20000000000*(K+1) ≤ n)
    (hj : j ≤ n/40000000000) (hk : k ≤ K) : window n j k := by
  unfold window
  omega

lemma uniform_error {h K j : ℕ} (hn : 100000000000*(h+2+1) ≤ n)
    (hf : Factorization s χ) (hk : 3 + 2*(4*h+1) ≤ K) (hw : window n (j-(4*h+1)) K) :
    |((j:ℝ)+1) * b s χ (j+1) - ∑ i ∈ range (4*h+2), coeff s χ i * back (b s χ) i j| ≤
      constant (h+2) (4*h+1) K * (1/16:ℝ)^j / (n:ℝ)^(h+1) := by
  rw [expansion (by omega) hf j (4*h+1), add_sub_cancel_left]
  refine (remainder_bound hn hf hk hw).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm : 0 ≤ major (h+2) := le_trans zero_le_one (major_ge _)
  have hp := rate_nonneg K
  exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (shift_bound (4*h+1) j) hm)
      (pow_nonneg hp _)).trans_eq (by unfold constant; ring)

end

end RainbowMatchings.Returns

namespace RainbowMatchings

open Returns

/-- All orders of the local first-return expansion, uniformly over all factorizations. -/
theorem first_returns : ∀ h : ℕ, Orders.LocalInput h := by
  intro h
  let D := 4*h+1
  let K := 3+2*D
  let H := h+2
  refine ⟨40000000000, by decide, constant H D K, (major_ge H).trans (major_le _ _ _),
    max (100000000000*(H+1)) (20000000000*(K+1)), ?_⟩
  intro n hn s χ hf
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hn' : 4 ≤ n := by omega
  refine ⟨coeff s χ, coeff_zero _ _, Local.b_zero _ _, ?_, ?_,
    fun j _ => initial_eq hn' hf j, ?_⟩
  · intro j hj
    exact (b_bound hn₁ hf (index_window hn₂ hj (Nat.zero_le K))).trans
      (mul_le_mul_of_nonneg_right (major_le H D K) (by positivity))
  · intro i hi
    have hk : 3 + 2*i ≤ K := by unfold K D; omega
    exact (coeff_bound hn' hf hk).trans
      (div_le_div_of_nonneg_right (rate_le H K hi) (by positivity))
  · intro j hj
    exact uniform_error hn₁ hf (le_refl K)
      (index_window hn₂ ((Nat.sub_le _ _).trans hj) (le_refl K))

end RainbowMatchings
