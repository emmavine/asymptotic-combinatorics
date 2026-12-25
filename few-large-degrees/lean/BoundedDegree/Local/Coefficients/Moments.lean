module

public import BoundedDegree.Local.Coefficients.Exact

@[expose] public section

/-!
# The moments `m₃`, `m₄` of the local measure (Lemma XIV.2)
-/

namespace BoundedDegree.Local

open Finset Complex
open scoped Real Classical

noncomputable section

lemma choose_ratio {j a m i : ℕ} (hi : i ≤ m) (hm : m ≤ j) (hia : i ≤ a) (haj : a ≤ j) :
    (j - m).choose (a - i) * j.descFactorial m
      = j.choose a * (a.descFactorial i * (j - a).descFactorial (m - i)) := by
  by_cases h : m - i ≤ j - a
  · have h1 : a - i ≤ j - m := by omega
    refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos (a - i))
      (Nat.factorial_pos (j - a - (m - i)))) (Nat.factorial_pos (j - m))) ?_
    have e1 := Nat.choose_mul_factorial_mul_factorial h1
    rw [show j - m - (a - i) = j - a - (m - i) by omega] at e1
    have e2 := Nat.factorial_mul_descFactorial hm
    have e3 := Nat.choose_mul_factorial_mul_factorial haj
    have e4 := Nat.factorial_mul_descFactorial hia
    have e5 := Nat.factorial_mul_descFactorial h
    calc _ = ((j - m).choose (a - i) * (a - i).factorial * (j - a - (m - i)).factorial)
          * ((j - m).factorial * j.descFactorial m) := by ring
      _ = (j - m).factorial * j.factorial := by rw [e1, e2]
      _ = (j.choose a * ((a - i).factorial * a.descFactorial i)
            * ((j - a - (m - i)).factorial * (j - a).descFactorial (m - i))) * (j - m).factorial := by
          rw [e4, e5, e3]; ring
      _ = _ := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j - a < m - i)]
    ring

/-- `Λ[ξ^m]` with falling factorials (sampling without replacement). -/
theorem mom_falling {j a m : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < j) (hm : m ≤ j) :
    mom j a m = (Real.sqrt (j * (a / j) * (1 - a / j)) : ℂ) ^ m
      * (∑ i ∈ range (m + 1), (-1) ^ (m - i) * (m.choose i : ℂ)
          * (a.descFactorial i : ℂ) * ((j - a).descFactorial (m - i) : ℂ)
          / (((a : ℂ) / j) ^ i * (((j : ℂ) - a) / j) ^ (m - i))) / (j.descFactorial m : ℂ) := by
  have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hja : (j : ℂ) - a ≠ 0 := by
    have : (j : ℂ) - a = ((j - a : ℕ) : ℂ) := by rw [Nat.cast_sub (by omega)]
    rw [this]; exact_mod_cast (by omega : j - a ≠ 0)
  have hD : (j.descFactorial m : ℂ) ≠ 0 := by
    have : j.descFactorial m ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast this
  have hC : (j.choose a : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : a ≤ j)).ne'
  have hP : (((a : ℝ) / j : ℝ) : ℂ) = (a : ℂ) / j := by push_cast; ring
  have hQ : ((1 - (a : ℝ) / j : ℝ) : ℂ) = ((j : ℂ) - a) / j := by push_cast; field_simp
  have hθ : (theta ((a : ℝ) / j) j a : ℂ)
      = (j.choose a : ℂ) * ((a : ℂ) / j) ^ a * (((j : ℂ) - a) / j) ^ (j - a) := by
    rw [← hP, ← hQ, theta]; push_cast; ring
  rw [mom_eq ha1 ha hm, hθ, hP, hQ, mul_div_assoc, mul_div_assoc]
  congr 1
  rw [sum_div, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have him : i ≤ m := by rw [mem_range] at hi; omega
  have hP0 : (a : ℂ) / j ≠ 0 := div_ne_zero ha0 hj0
  have hQ0 : ((j : ℂ) - a) / j ≠ 0 := div_ne_zero hja hj0
  split_ifs with hia
  · have h := congrArg (fun n : ℕ => (n : ℂ)) (choose_ratio him hm hia (by omega))
    simp only [Nat.cast_mul] at h
    by_cases h2 : m - i ≤ j - a
    · have eP : ((a : ℂ) / j) ^ a = ((a : ℂ) / j) ^ (a - i) * ((a : ℂ) / j) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hia]
      have eQ : (((j : ℂ) - a) / j) ^ (j - a)
          = (((j : ℂ) - a) / j) ^ (j - m - (a - i)) * (((j : ℂ) - a) / j) ^ (m - i) := by
        rw [← pow_add]; congr 1; omega
      have eC : ((j - m).choose (a - i) : ℂ) = (j.choose a : ℂ)
          * ((a.descFactorial i : ℂ) * ((j - a).descFactorial (m - i) : ℂ)) / (j.descFactorial m : ℂ) :=
        eq_div_of_mul_eq hD h
      rw [eP, eQ, eC]
      generalize (a : ℂ) / j = P at hP0 ⊢
      generalize ((j : ℂ) - a) / j = Q at hQ0 ⊢
      field_simp
    · have z1 : (j - a).descFactorial (m - i) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have z2 : (j - m).choose (a - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [z1, z2]
  · have z : a.descFactorial i = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [z]

private lemma cast_desc (x k : ℕ) : ((x.descFactorial k : ℕ) : ℂ) = ∏ i ∈ range k, ((x : ℂ) - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, prod_range_succ, ← ih, Nat.cast_mul, mul_comm]
    by_cases h : k ≤ x
    · rw [Nat.cast_sub h]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : x < k)]; simp

/-- `Λ[ξ³]`. -/
theorem mom_three {j a : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < j) (hj : 3 ≤ j) :
    mom j a 3 = (Real.sqrt (j * (a / j) * (1 - a / j)) : ℂ)
      * (2 * ((j : ℂ) - 2 * a) * j / ((j - 1) * (j - 2) * a * (1 - a / j))) := by
  have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hja : (j : ℂ) - a ≠ 0 := by
    have : (j : ℂ) - a = ((j - a : ℕ) : ℂ) := by rw [Nat.cast_sub (by omega)]
    rw [this]; exact_mod_cast (by omega : j - a ≠ 0)
  have h1 : (j : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : j ≠ 1)
  have h2 : (j : ℂ) - 2 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : j ≠ 2)
  have hq : (1 : ℂ) - a / j = (j - a) / j := by field_simp
  rw [mom_falling ha1 ha hj, pow_succ (Real.sqrt (j * (a / j) * (1 - a / j)) : ℂ) 2,
    sqrt_sq_C (by omega) (by omega), hq]
  simp only [sum_range_succ, sum_range_zero, cast_desc, prod_range_succ, prod_range_zero,
    Nat.cast_sub (by omega : a ≤ j), Nat.choose]
  push_cast
  field_simp
  ring

/-- `Λ[ξ⁴]`. -/
theorem mom_four {j a : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < j) (hj : 4 ≤ j) :
    mom j a 4 = (3 * (j : ℂ) ^ 4 - 6 * (j : ℂ) ^ 4 / (a * (1 - a / j)) + 18 * (j : ℂ) ^ 3)
      / (j * (j - 1) * (j - 2) * (j - 3)) := by
  have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hja : (j : ℂ) - a ≠ 0 := by
    have : (j : ℂ) - a = ((j - a : ℕ) : ℂ) := by rw [Nat.cast_sub (by omega)]
    rw [this]; exact_mod_cast (by omega : j - a ≠ 0)
  have h1 : (j : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : j ≠ 1)
  have h2 : (j : ℂ) - 2 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : j ≠ 2)
  have h3 : (j : ℂ) - 3 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : j ≠ 3)
  have hq : (1 : ℂ) - a / j = (j - a) / j := by field_simp
  have e4 : ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
  rw [mom_falling ha1 ha hj, e4 (Real.sqrt (j * (a / j) * (1 - a / j)) : ℂ),
    sqrt_sq_C (by omega) (by omega), hq]
  simp only [sum_range_succ, sum_range_zero, cast_desc, prod_range_succ,
    prod_range_zero, Nat.cast_sub (by omega : a ≤ j), Nat.choose]
  push_cast
  field_simp
  ring

end

end BoundedDegree.Local
