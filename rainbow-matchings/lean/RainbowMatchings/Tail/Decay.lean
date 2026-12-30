module

public import RainbowMatchings.Tail.Filter

@[expose] public section

/-! Exponential suppression above any fixed positive proportion. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals Normalize Filter

namespace Tail

variable {n j m : ℕ} {s : Fin n} {χ : Coloring n} {d : ℕ}

theorem suppress {r : ℝ} (hr : 1 < r) (hd : r^d ≤ 9/8)
    (hj : m ≤ d*j) {u : ℝ} (hu : (5/4:ℝ)^j * |u| ≤ 2*r^m) :
    |u| ≤ 2 * (9/10:ℝ)^j := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (5/4:ℝ)^j)
  apply hu.trans
  rw [mul_left_comm ( (5/4:ℝ)^j) 2,← mul_pow,show (5/4:ℝ) * (9/10) = 9/8 by norm_num]
  have he := pow_le_pow_right₀ hr.le hj
  rw [pow_mul] at he
  exact mul_le_mul_of_nonneg_left
    (he.trans (pow_le_pow_left₀ (pow_nonneg (by linarith) _) hd _)) (by norm_num)

theorem tail (hd : 16 ≤ d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m → ∀ (s : Fin n) (χ : Coloring n),
      Factorization s χ → ∀ j ≤ m, n / d < j → |D n j * b s χ j| ≤ 1 / (n:ℝ)^3 := by
  obtain ⟨r,hr,hq⟩ := Circle.radius d
  obtain ⟨N,hN⟩ := uniform hr
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num)
  have he := ht.const_mul (2*(d:ℝ)^3)
  rw [mul_zero] at he
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds one_pos))
  refine ⟨N+d*J+1,?_⟩
  intro n hn m hm s χ h j hj hcut
  have hnj : n < d*j := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp hcut
  have hj' : J ≤ j := by
    by_contra! h
    have := Nat.mul_le_mul_left d h.le
    omega
  have hn' := Fin.pos s
  apply (suppress hr hq (by omega : m ≤ d*j) (hN n (by omega) m hm s χ h j hj)).trans
  rw [le_div_iff₀ (by positivity)]
  have he' : (n:ℝ) ≤ (d:ℝ)*j := by exact_mod_cast hnj.le
  calc
    _ ≤ 2*(9/10:ℝ)^j * ((d:ℝ)*j)^3 := by gcongr
    _ = 2*(d:ℝ)^3 * (j^3 * (9/10:ℝ)^j) := by ring
    _ ≤ _ := (hJ j hj').le

end Tail

end

end RainbowMatchings
