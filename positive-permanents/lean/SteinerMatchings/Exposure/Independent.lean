module

public import SteinerMatchings.Exposure.Jensen

@[expose] public section

/-! A repeated letter inside an independent row may be charged at the full price of a collision. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {d n N : ℕ} {β : ℝ} {P : Fin n → ℝ} {s : Finset (Fin d)}

def iid (β : ℝ) (N : ℕ) (P : Fin n → ℝ) (s : Finset (Fin d)) (x : Word d n) :=
  internal β P s x * (N:ℝ)^(ties s x)

theorem iid_nonneg (hβ : 0 < β) (hP : ∀ i, 0 ≤ P i) (x : Word d n) :
    0 ≤ iid β N P s x :=
  mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun _ _ => hP _)) (by positivity)

theorem iid_insert {i : Fin d} (hi : i ∉ s) (x : Word d n) (y : Fin n) :
    iid β N P (insert i s) (Function.update x i y) =
      (if y ∈ s.image x then N * (β⁻¹)^2 else P y) * iid β N P s x := by
  have he : s.image (Function.update x i y) = s.image x := by
    refine image_congr fun j hj => ?_
    exact Function.update_of_ne (by rintro rfl; exact hi hj) _ _
  have ht := card_image_le (s := s) (f := x)
  simp only [iid,internal,ties,image_insert,he,Function.update_self,card_insert_of_notMem hi]
  by_cases hy : y ∈ s.image x
  · rw [if_pos hy,insert_eq_of_mem hy,show s.card + 1 - (s.image x).card =
      s.card - (s.image x).card + 1 by omega,mul_add,mul_one,pow_add,pow_succ]
    ring
  · rw [if_neg hy,card_insert_of_notMem hy,prod_insert hy,Nat.add_sub_add_right]
    ring

theorem iid_step (hβ : 0 < β) (hP : ∀ i, 0 ≤ P i) (hS : ∑ i, P i ≤ 3*n)
    (hN : (d:ℝ)*N*(β⁻¹)^2 ≤ n) {i : Fin d} (hi : i ∉ s) (x : Word d n) :
    ∑ y, iid β N P (insert i s) (Function.update x i y) ≤ 4*n * iid β N P s x := by
  simp only [iid_insert hi,← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (iid_nonneg hβ hP _)
  have he (y : Fin n) :
      (if y ∈ s.image x then N*(β⁻¹)^2 else P y) ≤
      (if y ∈ s.image x then N*(β⁻¹)^2 else 0) + P y := by
    split
    · exact le_add_of_nonneg_right (hP y)
    · simp
  refine (sum_le_sum (s := univ) (fun y _ => he y)).trans ?_
  have hc : ((s.image x).card:ℝ) ≤ d := by
    exact_mod_cast card_image_le.trans ((card_le_univ s).trans_eq (Fintype.card_fin _))
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,← mul_assoc]
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (Nat.cast_nonneg (α := ℝ) N)) (sq_nonneg β⁻¹)
  linarith

theorem iid_sum (hn : 0 < n) (hβ : 0 < β) (hP : ∀ i, 0 ≤ P i)
    (hS : ∑ i, P i ≤ 3*n) (hN : (d:ℝ)*N*(β⁻¹)^2 ≤ n) (s : Finset (Fin d)) :
    ∑ x, iid β N P s x ≤ 4^s.card * (n:ℝ)^d := by
  induction s using Finset.induction_on with
  | empty => simp [iid,internal,ties]
  | @insert i s hi ih =>
    refine le_of_mul_le_mul_left ?_ (show 0 < (Fintype.card (Fin n):ℝ) by simp; positivity)
    rw [← sum_update i (iid β N P (insert i s))]
    refine (sum_le_sum (s := univ) fun x _ => iid_step hβ hP hS hN hi x).trans ?_
    rw [← mul_sum,card_insert_of_notMem hi,pow_succ,Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 4*(n:ℝ))).trans_eq ?_
    ring

theorem iid_uniform (hn : 0 < n) (hβ : 0 < β) (hP : ∀ i, 0 ≤ P i)
    (hS : ∑ i, P i ≤ 3*n) (hN : (d:ℝ)*N*(β⁻¹)^2 ≤ n) (s : Finset (Fin d)) :
    ∑ x, iid β N P s x ≤ 4^d * (n:ℝ)^d :=
  (iid_sum hn hβ hP hS hN s).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) ((card_le_univ s).trans_eq (Fintype.card_fin _)))
    (by positivity))

end Exposure

end

end SteinerMatchings
