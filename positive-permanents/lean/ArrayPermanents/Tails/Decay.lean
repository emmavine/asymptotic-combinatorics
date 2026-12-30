module

public import ArrayPermanents.Tails.Setting

@[expose] public section

/-! Decay for a large scale or a large loss. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings Real Bundles Multi Layers Profiles Charges
open SteinerMatchings.Budget (damp)

namespace Tails

variable {d n k j l N r p : ℕ} {w : Weights d n} {u : Bundle d n}
    {β H τ C α t η δ : ℝ}

theorem large_width (hd : 4 ≤ d) (hn : 0 < n) (hδ : 0 < δ) (hη : 0 < η)
    (hN : (d:ℝ) ≤ δ*n*η^2) (hb : η ≤ Scalar.scale d 0 n j) :
    (1/2:ℝ)^j ≤ δ := by
  have he := Budget.scale_eq (d := d) (R := 0) (N := j) hn
  rw [Nat.add_zero,Nat.cast_mul] at he
  have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le hb 2) (Nat.cast_nonneg n)
  rw [he] at hx
  have hy : (1:ℝ) ≤ δ*j := by
    have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [← mul_le_mul_iff_right₀ hp]
    linarith only [hN,mul_le_mul_of_nonneg_left hx hδ.le]
  rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
  exact hy.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le) hδ.le)

theorem large_loss (hd : 4 ≤ d) (hδ : 0 < δ) (hN : 8*(d:ℝ) ≤ δ*n*η)
    (ht : η ≤ τ) : damp d n τ ≤ δ := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [damp,neg_div,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (n:ℝ)*τ/(8*d) ≤ exp ((n:ℝ)*τ/(8*d)) by
      linarith [add_one_le_exp ((n:ℝ)*τ/(8*d))]) hδ.le)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hN,mul_le_mul_of_nonneg_left ht (show 0 ≤ δ*n by positivity)]

theorem order_damp (h : Data w u) (hδ : 0 < δ) (hη : 0 < η)
    (hN : (d:ℝ) ≤ δ*n*η^2) (hM : 8*(d:ℝ) ≤ δ*n*η)
    (hlarge : η ≤ Scalar.scale d 0 n j ∨ η ≤ loss w u) :
    (1/4:ℝ)^j * damp d n (loss w u) ≤ δ*(1/2)^j := by
  have he : (1/4:ℝ)^j = (1/2:ℝ)^j * (1/2:ℝ)^j := by rw [← mul_pow]; norm_num
  have hc : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [he,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases hlarge with hb|ht
  · exact (mul_le_of_le_one_right (by positivity) (Budget.damp_le _ _ (loss_nonneg h))).trans
      (large_width h.dim h.frame.size hδ hη hN hb)
  · exact (mul_le_of_le_one_left (Budget.damp_pos _ _ _).le hc).trans
      (large_loss h.dim hδ hM ht)

end Tails

end

end ArrayPermanents
