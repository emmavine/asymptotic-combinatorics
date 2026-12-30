module

public import ArrayPermanents.Deletion.Estimate

@[expose] public section

/-! Uniform two-cell bound from the unmarked estimate. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Deletion

variable {d n m : ℕ} {w : Weights d n}

theorem scale_eq (hd : 2 ≤ d) (hm : 0 < m) (hn : n = m+2) :
    scale d m * ((n:ℝ)^(d-2))^2 = scale d n * (m / (n:ℝ)) *
      ((n:ℝ)/m)^m * ((n:ℝ)/(m+1))^(d-1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [scale,scale,hn,Nat.factorial_succ,Nat.factorial_succ]
  simp only [Nat.add_sub_cancel,show r+2-1 = r+1 by omega,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,div_pow,mul_pow]
  rw [show (m:ℝ) + 1 + 1 = (m:ℝ) + 2 by ring]
  simp only [pow_add,pow_one]
  field_simp

def constant (d : ℕ) := 3 * Real.exp 2 ^ d * 2^(d-1)

theorem cost (hd : 2 ≤ d) (hm : 0 < m) (hn : n = m+2) :
    (((n:ℝ)/m)^m)^(d-1) * (3 * scale d m) ≤
      constant d * scale d n / ((n:ℝ)^(d-2))^2 := by
  have hn' : 0 < n := by omega
  have h₁ : (m:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (show m ≤ n by omega))
  have h₂ : (n:ℝ)/(m+1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity),hn]
    push_cast
    linarith
  have hs : 0 ≤ scale d n := by unfold scale; positivity
  rw [le_div_iff₀ (by positivity),mul_assoc, mul_assoc (3:ℝ),scale_eq hd hm hn]
  have ht := power_est hm hn
  grw [h₁,h₂,ht,ht]
  unfold constant
  rw [show Real.exp 2 ^ d = Real.exp 2 ^ (d-1) * Real.exp 2 from by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  exact le_of_eq (by ring)

theorem two_cells (hd : 2 ≤ d) (hs : StationaryFormula d) : TwoCells d := by
  obtain ⟨N,hN,h⟩ := rough hs
  have hc : 0 < constant d := by unfold constant; positivity
  refine ⟨constant d,hc,N+2,by omega,?_⟩
  intro n hn w hw x y hxy
  let m := n-2
  have hn' : n = m+2 := by unfold m; omega
  have hm : 0 < m := by unfold m; omega
  have hx := hw.nonneg x
  have hy := hw.nonneg y
  by_cases ha : ∀ i, x i ≠ y i
  · obtain ⟨f,hf⟩ := parts hn' ha
    apply (compare hm hn' hw hxy f hf).trans
    apply (mul_le_mul_of_nonneg_left (h m (by omega) _ (law hm (by omega) hw f))
      (by positivity)).trans
    rw [mul_assoc (w x * w y)]
    apply (mul_le_mul_of_nonneg_left (cost hd hm hn') (mul_nonneg hx hy)).trans
    exact le_of_eq (by ring)
  · push Not at ha
    obtain ⟨i,hi⟩ := ha
    have he : marked x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      exact hxy (separate hS i (data hS).2.2.1 (data hS).2.2.2 hi)
    change (∑ S ∈ marked x y, ∏ e ∈ S, w e) ≤ _
    rw [he,sum_empty]
    unfold scale
    positivity

end Deletion

end

end ArrayPermanents
