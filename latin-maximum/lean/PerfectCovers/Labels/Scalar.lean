module

public import PerfectCovers.Labels.Statement
public import PerfectCovers.LocalLaw.Factorization
public import PerfectCovers.LocalLaw.Skeleton
public import PerfectCovers.Half.Incidence

@[expose] public section

/-! Passing from blockwise character estimates to uniform control of cell products. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Labelling

variable {n : ℕ} {L : Square n} {A : Finset (Point n)} {M K d ε : ℝ}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

theorem three_cost (a b : Fin 3 → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) :
    ‖(∏ i, a i) - ∏ i, b i‖^2 ≤ 4*∑ i, ‖a i-b i‖^2 := by
  rw [Fin.prod_univ_three,Fin.prod_univ_three,Fin.sum_univ_three]
  have h₁ := square_split (a 0*a 1*a 2) (a 0*a 1*b 2) (b 0*b 1*b 2)
  have h₂ := square_split (a 0*a 1) (a 0*b 1) (b 0*b 1)
  simp only [← mul_sub,← sub_mul,norm_mul,ha,hb,one_mul,mul_one] at h₁ h₂
  linarith only [h₁,h₂,sq_nonneg ‖a 2-b 2‖]

theorem vertex_sum (hL : IsLatin L) (i : Fin 3) (f : Fin n → ℝ) :
    ∑ p, f (vertex L p i).2 = n*∑ x, f x := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, i ≠ j := ⟨i+1,by fin_cases i <;> decide⟩
  exact (sum_pair hL hj (fun x _ => f x)).trans (by simp [← mul_sum])

theorem scalar_error (hM : 0 < M) (hL : IsLatin L) {s : Point n}
    (a : Coord n → G) (χ : AddChar G ℂ) (h : faithful L M s)
    (he : Rays (34*M) s (frequency a χ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∑ p, ‖c * χ (defect L a p) - 1‖^2 ≤ 1000*M*n := by
  unfold Rays at he
  choose c hc hE using he
  let v := fun w : Coord n => c w.1 * frequency a χ w
  have hv : flat v := by
    intro w
    unfold v
    rw [norm_mul,hc,Local.frequency_flat a χ w,one_mul]
  have hu (p : Cell n) : productAt L v p = (∏ i, c i) * χ (defect L a p) := by
    rw [← Local.char_prod,productAt,productAt,← prod_mul_distrib]
    rfl
  have hx (i : Fin 3) :
      ∑ p, ‖s (vertex L p i) - v (vertex L p i)‖^2 ≤ n*(34*M) := by
    exact (vertex_sum hL i (fun x => ‖s (i,x)-v (i,x)‖^2)).trans_le
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))
  have hg : ∑ p, ‖productAt L s p - productAt L v p‖^2 ≤ 408*M*n := by
    refine (sum_le_sum (fun p _ => three_cost (fun i => s (vertex L p i))
      (fun i => v (vertex L p i)) (fun _ => h.1 _) (fun _ => hv _))).trans ?_
    rw [← mul_sum,sum_comm]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hx i))
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

  refine ⟨∏ i, c i,by simp [norm_prod,hc],?_⟩
  simp only [← hu]
  refine (sum_le_sum (fun p _ => square_split (productAt L v p) (productAt L s p) 1)).trans ?_
  simp only [← mul_sum,sum_add_distrib, norm_sub_rev (productAt L v _) (productAt L s _)]
  have hs := h.2
  unfold slack at hs
  have hn := mul_nonneg hM.le (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hs,hg,hn]

end Labelling

end

end PerfectCovers
