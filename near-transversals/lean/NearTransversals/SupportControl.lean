module

public import NearTransversals.FreshWeights

@[expose] public section

/-! Marginal controls for singleton and paired components. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {L Ω : Type*} [Fintype L] [DecidableEq L] [Fintype Ω]
variable {n : ℕ} {a b R : ℝ} {μ : Finset L → ℝ}

theorem diagonal_mass (p : Ω → ℝ) (A : Ω → Finset L) :
    ∑ S, diagWeight (push p A) S = 2 * ∑ v, p v * flag ((A v).card = 1) := by
  rw [← push_sum p A (fun S => flag (S.card = 1)),mul_sum]
  exact sum_congr rfl fun S _ => by by_cases hs : S.card = 1 <;> simp [diagWeight,flag,hs]

theorem paired_mass (p : Ω → ℝ) (A : Ω → Finset L) :
    ∑ S, pairWeight (push p A) S =
      ∑ v, p v * (push p A (A v) * flag ((A v).card = 3)) := by
  rw [← push_sum p A (fun S => push p A S * flag (S.card = 3))]
  exact sum_congr rfl fun S _ => by by_cases hs : S.card = 3 <;> simp [pairWeight,flag,hs,sq]

theorem Law.controlled_single (h : Law n R 3 μ) (hn : 0 < n) (ha : 0 ≤ a) (hu : a ≤ 6)
    (hd : ∑ S, diagWeight μ S = a/n) : Controlled n 1 a (diagWeight μ) where
  pos := hn
  nonneg S := by unfold diagWeight; split <;> simp [h.nonneg]
  lo := ha
  hi := hu
  total := by rw [pow_one,hd]
  loss := by rw [pow_one,hd,sub_self]; positivity
  point x := by
    have hh := mul_le_mul_of_nonneg_left (h.repeatedAt x) (show (0:ℝ) ≤ 2 by norm_num)
    rw [mul_sum] at hh
    refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) (hh.trans ?_)
    · by_cases hs : S.card = 1 <;> simp [Repeated,diagWeight,flag,hs,mul_assoc]
    · rw [pow_one,← sq,← mul_div_assoc]
      gcongr; norm_num

theorem Law.controlled_double (h : Law n R 3 μ) (hn : 0 < n) (hb : 0 ≤ b) (hu : b ≤ 6)
    (hp : ∀ S, S.card = 3 → μ S ≤ 6/(n:ℝ)^2) (ht : ∑ S, pairWeight μ S ≤ b/(n:ℝ)^2)
    (hl : b/(n:ℝ)^2 - ∑ S, pairWeight μ S ≤ 6/((n:ℝ)^2*n)) :
    Controlled n 2 b (pairWeight μ) where
  pos := hn
  nonneg S := by unfold pairWeight; split <;> positivity
  lo := hb
  hi := hu
  total := ht
  loss := hl
  point x := by
    have hh := mul_le_mul_of_nonneg_left (h.marginal x)
      (show (0:ℝ) ≤ 6/(n:ℝ)^2 by positivity)
    rw [mul_sum] at hh
    refine le_trans (sum_le_sum fun S _ => ?_) (hh.trans_eq (by rw [div_mul_div_comm]; norm_num))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (flag_nonneg _)
    rw [pairWeight]
    split
    · rw [sq]; exact mul_le_mul_of_nonneg_right (hp S ‹_›) (h.nonneg _)
    · exact mul_nonneg (by positivity) (h.nonneg _)

end

end NearTransversals.Reveal
