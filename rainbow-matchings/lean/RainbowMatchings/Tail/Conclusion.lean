module

public import RainbowMatchings.Tail.Decay

@[expose] public section

/-! Uniform truncation at the requested window. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals Normalize Filter

namespace Tail

variable {n j m : ℕ} {s : Fin n} {χ : Coloring n} {d : ℕ}

theorem global_estimate : GlobalEstimate := by
  intro d hd
  obtain ⟨N,hN⟩ := tail hd
  refine ⟨N+2,?_⟩
  intro n hn m hm s χ h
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
    _ ≤ ∑ _j ∈ A, 1/(n:ℝ)^3 := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
      rw [mem_range] at h₁ h₂
      exact hN n (by omega) m hm s χ h j (by omega) (by omega)
    _ = (A.card:ℝ) * (1/(n:ℝ)^3) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (n:ℝ) * (1/(n:ℝ)^3) := by gcongr
    _ = _ := by field_simp

end Tail

end

end RainbowMatchings
