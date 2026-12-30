module

public import ArrayPermanents.Extrema.Pairs

@[expose] public section

/-! Weighted incidences of one and two prescribed cells. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w f : Weights d n} {C : ℝ}

def productOn (w : Weights d n) (S : Finset (Cell d n)) := ∏ x ∈ S, w x

def throughOne (w : Weights d n) (x : Cell d n) : ℝ :=
  ∑ S ∈ (diagonals d n n).filter (fun S => x ∈ S), productOn w S

def throughTwo (w : Weights d n) (x y : Cell d n) : ℝ :=
  ∑ S ∈ (diagonals d n n).filter (fun S => x ∈ S ∧ y ∈ S), productOn w S

theorem signs (hw : Polystochastic w) (S : Finset (Cell d n)) : 0 ≤ productOn w S :=
  prod_nonneg fun x _ => hw.nonneg x

theorem product_total (w : Weights d n) :
    ∑ S ∈ diagonals d n n, productOn w S = permanent w n := rfl

theorem diag_card {S : Finset (Cell d n)} (hs : S ∈ diagonals d n n) : S.card = n :=
  (mem_powersetCard.mp (mem_filter.mp hs).1).2

theorem visit_sum (w f : Weights d n) :
    ∑ S ∈ diagonals d n n, productOn w S * (∑ x ∈ S, f x) =
      ∑ x, f x * throughOne w x := by
  simp only [throughOne,sum_filter,mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun S _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl fun x _ => mul_comm _ _

theorem through_total (w : Weights d n) :
    ∑ x, throughOne w x = (n:ℝ) * permanent w n := by
  have he := visit_sum w (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at he
  rw [← he,← product_total,mul_sum]
  exact sum_congr rfl fun S hs => by rw [diag_card hs,mul_comm]

theorem pair_visit_sum (w f : Weights d n) :
    ∑ S ∈ diagonals d n n, productOn w S * pairSum f S =
      ∑ x, ∑ y ∈ univ.erase x, f x * f y * throughTwo w x y := by
  simp only [throughTwo,sum_filter,mul_sum]
  conv_rhs =>
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun S _ => ?_
  have hi (x : Cell d n) :
      ∑ y ∈ univ.erase x, f x * f y * (if x ∈ S ∧ y ∈ S then productOn w S else 0) =
      if x ∈ S then productOn w S * (f x * ∑ y ∈ S.erase x, f y) else 0 := by
    by_cases hx : x ∈ S
    · have hset : (univ.erase x).filter (fun y => y ∈ S) = S.erase x := by
        ext t
        simp
      simp only [hx,true_and,if_true,mul_ite,mul_zero,← sum_filter,hset,mul_sum]
      exact sum_congr rfl fun y _ => by ring
    simp [hx]
  simp only [hi,← sum_filter,filter_mem_eq_inter,univ_inter,pairSum,mul_sum]

theorem pair_visit_bound (hw : Polystochastic w) (hf : ∀ x, 0 ≤ f x)
    (hC : 0 ≤ C) (hpair : ∀ x y, x ≠ y → throughTwo w x y ≤ C * w x * w y) :
    ∑ S ∈ diagonals d n n, productOn w S * pairSum f S ≤ C * (∑ x, f x * w x)^2 := by
  rw [pair_visit_sum]
  let g := fun x => f x * w x
  have hg (x) : 0 ≤ g x := mul_nonneg (hf x) (hw.nonneg x)
  calc
    _ ≤ C * pairSum g univ := by
      simp only [pairSum,mul_sum]
      refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
      refine (mul_le_mul_of_nonneg_left (hpair x y (mem_erase.mp hy).1.symm)
        (mul_nonneg (hf x) (hf y))).trans_eq ?_
      unfold g
      ring
    _ ≤ _ := by
      rw [pair_eq]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)) hC

end

end ArrayPermanents.Extrema
