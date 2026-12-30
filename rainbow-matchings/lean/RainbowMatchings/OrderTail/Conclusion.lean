module

public import RainbowMatchings.Tail.Conclusion
public import RainbowMatchings.Orders.Data

@[expose] public section

/-! Both truncation errors decay faster than any fixed power. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals Normalize Filter Tail

namespace HighTail

theorem delayed (d : ℕ) (hd : 16 ≤ d) (p : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ n/d, (1/4:ℝ)^j ≤ 1/(n:ℝ)^p := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one p (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)
  have he := ht.const_mul ((2*(d:ℝ))^p)
  rw [mul_zero] at he
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds one_pos))
  refine ⟨(J+1)*d,?_⟩
  intro n hn j hj
  have hg : J+1 ≤ n / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hn
  have hl : n < (j+1)*d := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (by omega)
  have h₁ : n ≤ 2*d*j := by
    have := Nat.mul_le_mul_right d (by omega : j+1 ≤ 2*j)
    rw [mul_right_comm]
    omega
  have hd' : 0 < d := by omega
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  rw [le_div_iff₀ (by positivity)]
  have he' : (n:ℝ) ≤ 2*d*j := by exact_mod_cast h₁
  calc
    _ ≤ (1/4:ℝ)^j * (2*(d:ℝ)*j)^p := by gcongr
    _ = (2*(d:ℝ))^p * (j^p * (1/4:ℝ)^j) := by ring
    _ ≤ _ := (hJ j (by omega)).le

theorem negligible (d : ℕ) (hd : 16 ≤ d) (p : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m → ∀ (s : Fin n) (χ : Coloring n),
      Factorization s χ → ∀ j ≤ m, n / d < j → |D n j * b s χ j| ≤ 1 / (n:ℝ)^(p+1) := by
  obtain ⟨r,hr,hq⟩ := Circle.radius d
  obtain ⟨N,hN⟩ := uniform hr
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one (p+1) (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num)
  have he := ht.const_mul (2*(d:ℝ)^(p+1))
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
    _ ≤ 2*(9/10:ℝ)^j * ((d:ℝ)*j)^(p+1) := by gcongr
    _ = 2*(d:ℝ)^(p+1) * (j^(p+1) * (9/10:ℝ)^j) := by ring
    _ ≤ _ := (hJ j hj').le

theorem all_orders_tail : Orders.TailEstimate := by
  intro d hd p
  obtain ⟨N,hN⟩ := negligible d hd p
  obtain ⟨J,hJ⟩ := delayed d hd p
  refine ⟨N+J+2,?_⟩
  intro n hn
  refine ⟨hJ n (by omega),?_⟩
  intro m hm s χ h
  have hn' := Fin.pos s
  have hm' : n / d ≤ m := by
    have ht : n / d < m+1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by
      have := Nat.mul_le_mul_left (m+1) hd
      omega)
    omega
  let A := range (m+1) \ range (n/d+1)
  have he : range (n/d+1) ⊆ range (m+1) := range_mono (Nat.succ_le_succ hm')
  rw [finite_sum hm (by omega) h,window,← sum_sdiff_eq_sub he]
  have hc : A.card ≤ n := (card_le_card (sdiff_subset (s:=range (m+1)))).trans
    (by rw [card_range]; omega)
  calc
    _ ≤ ∑ j ∈ A, |D n j * b s χ j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ A, 1/(n:ℝ)^(p+1) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
      rw [mem_range] at h₁ h₂
      exact hN n (by omega) m hm s χ h j (by omega) (by omega)
    _ = (A.card:ℝ) * (1/(n:ℝ)^(p+1)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (n:ℝ) * (1/(n:ℝ)^(p+1)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end HighTail

end

end RainbowMatchings
