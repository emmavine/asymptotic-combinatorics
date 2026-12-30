module

public import ArrayPermanents.Coefficients.ShortWords

@[expose] public section

/-! Second active coefficient expressed in terms of the squared density. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


theorem spike_sum (hn : 0 < n) (x : Fin n) : ∑ y, spike x y = 0 := by
  simp [spike,sum_sub_distrib,hn.ne']

theorem spike_expectation (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (x : Cell d n) :
    (∑ y, (prob w y:ℂ) * ∏ i, spike (x i) (y i)) = (prob w x:ℂ) - 1/(n:ℂ)^d := by
  have hh := center_product hd hn hw (fun i => spike (x i)) (fun _ => 1/(n:ℂ))
    (fun _ => spike_sum hn _)
  have he (y : Cell d n) : (∏ i, (spike (x i) (y i) + 1/(n:ℂ))) =
      if x = y then 1 else 0 := by
    by_cases h : x = y
    · simp [spike,h]
    rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [spike,hi])
  simp only [he,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true,
    prod_const,card_univ,Fintype.card_fin,div_pow,one_pow] at hh
  exact eq_sub_iff_add_eq.mpr hh.symm

def rowsPair (d n : ℕ) : Rows d n 2 ≃ Cell d n × Cell d n where
  toFun v := (v 0,v 1)
  invFun v := ![v.1,v.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem two_rows (f : Cell d n → Cell d n → ℂ) :
    (∑ v : Rows d n 2, f (v 0) (v 1)) = ∑ x, ∑ y, f x y := by
  exact ((rowsPair d n).sum_comp (fun p => f p.1 p.2)).trans (Fintype.sum_prod_type _)

theorem sample_two (w : Weights d n) (v : Rows d n 2) :
    (sample w v:ℂ) = (prob w (v 0):ℂ) * (prob w (v 1):ℂ) := by
  rw [sample,Fin.prod_univ_two,Complex.ofReal_mul]

theorem prob_square (w : Weights d n) :
    (∑ x, prob w x * prob w x) = density w / (n:ℝ)^(d-1) := by
  simp only [prob,density,← sum_div,div_mul_div_comm,div_div,sq]

theorem pair_energy (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) :
    (∑ v : Rows d n 2, (sample w v:ℂ) * ∏ i, spike (v 0 i) (v 1 i)) =
      (density w:ℂ)/(n:ℂ)^(d-1) - 1/(n:ℂ)^d := by
  simp only [sample_two,mul_assoc]
  rw [two_rows (fun x y => (prob w x:ℂ)*((prob w y:ℂ)*∏ i, spike (x i) (y i)))]
  simp only [← mul_sum,spike_expectation hd hn hw,mul_sub,sum_sub_distrib,← sum_mul]
  rw [← Complex.ofReal_sum,hw.total hd hn,Complex.ofReal_one,one_mul]
  congr 1
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,prob_square,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_natCast]

theorem mean_two (hd : 0 < d) (hn : 2 ≤ n) (hw : Polystochastic w) :
    mean w 2 = (-(n:ℂ)/((n:ℂ)-1))^d *
      ((density w:ℂ)/(n:ℂ)^(d-1) - 1/(n:ℂ)^d) := by
  rw [← pair_energy hd (by omega) hw,mul_sum,mean]
  refine sum_congr rfl fun v _ => ?_
  simp only [read_two hn,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,column]
  ring

end

end ArrayPermanents.Coefficients
