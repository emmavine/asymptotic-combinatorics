module

public import PlexMaximum.Rare.Lift.Regular

@[expose] public section

/-! The two cell weights and their products along a duplex. -/

namespace PlexMaximum.Rare.Lift

open Finset LatinPlexes
open scoped Classical

noncomputable section

variable {q : ℕ} [NeZero q] {a : Fin (3*q) ≃ Letter q}

def score (a : Fin (3*q) ≃ Letter q) (u v : ℝ) (e : Cell (3*q)) : ℝ :=
  if (a e.1).2 = (a e.2).2 then u else v

theorem three_labels (d : ZMod 3) (u v : ℝ) :
    ∑ z : ZMod 3, (if d = z then u else v) = u + 2*v := by
  calc
    _ = ∑ z : ZMod 3, (v + if d = z then u-v else 0) := by
      refine sum_congr rfl fun z _ => ?_
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      simp
      ring

theorem score_sum (a : Fin (3*q) ≃ Letter q) (x : Fin (3*q)) (u v : ℝ) :
    ∑ y, score a u v (x,y) = q * (u + 2*v) := by
  calc
    _ = ∑ z : Letter q, if (a x).2 = z.2 then u else v :=
      a.sum_comp (fun z => if (a x).2 = z.2 then u else v)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [three_labels,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

theorem score_law (a : Fin (3*q) ≃ Letter q) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ 2) (hv' : v ≤ 2) (hs : u + 2*v = 3) :
    RowLaw (score a u v) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    unfold score
    split <;> assumption
  · intro x
    unfold score
    split <;> assumption
  · intro x
    rw [score_sum,hs]
    push_cast
    ring

theorem high_law (a : Fin (3*q) ≃ Letter q) : RowLaw (score a (3/2) (3/4)) := by
  apply score_law <;> norm_num

theorem low_law (a : Fin (3*q) ≃ Letter q) : RowLaw (score a (1/2) (5/4)) := by
  apply score_law <;> norm_num

theorem score_product (a : Fin (3*q) ≃ Letter q) (T : Finset (Cell (3*q)))
    (u v : ℝ) (hv : 0 < v) :
    ∏ e ∈ T, score a u v e = v^T.card * (u/v)^(hit a T) := by
  calc
    _ = ∏ e ∈ T, (v * if (a e.1).2 = (a e.2).2 then u/v else 1) := by
      refine prod_congr rfl fun e _ => ?_
      unfold score
      split
      · exact (mul_div_cancel₀ _ hv.ne').symm
      · exact (mul_one _).symm
    _ = _ := by
      rw [prod_mul_distrib,prod_const,← prod_filter,prod_const]
      rfl

theorem high_product (T : Finset (Cell (3*q))) (ht : T.card = 2*(3*q))
    (h : 3*q ≤ hit a T) :
    ((9:ℝ)/8)^(3*q) ≤ ∏ e ∈ T, score a (3/2) (3/4) e := by
  rw [score_product _ _ _ _ (by norm_num),ht,pow_mul (3/4:ℝ) 2 (3*q),
    show (3/2:ℝ)/(3/4) = 2 by norm_num]
  calc
    _ = ((3/4:ℝ)^2)^(3*q) * (2:ℝ)^(3*q) := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)

theorem low_product (T : Finset (Cell (3*q))) (ht : T.card = 2*(3*q))
    (h : hit a T = 0) :
    ((9:ℝ)/8)^(3*q) ≤ ∏ e ∈ T, score a (1/2) (5/4) e := by
  rw [score_product _ _ _ _ (by norm_num),ht,h,pow_zero,mul_one,pow_mul (5/4:ℝ) 2 (3*q)]
  exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/8)
    (by norm_num : (9:ℝ)/8 ≤ (5/4)^2) (3*q)

end

end PlexMaximum.Rare.Lift

