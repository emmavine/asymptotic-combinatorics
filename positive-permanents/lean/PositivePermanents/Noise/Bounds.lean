module

public import PositivePermanents.Noise.Floor
public import ArrayPermanents.Consequences.Near
public import ArrayPermanents.Extrema.Tail

@[expose] public section

/-! Size and sign of the central value and the permanent. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Mixture Filter Real
open scoped Topology

namespace Noise

variable {d n : ℕ} {w W : Weights d n} {δ ρ C ε : ℝ}

theorem nonnegative (hw : Polystochastic w) : 0 ≤ normalized w n := by
  have hp : 0 ≤ permanent w n :=
    sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw.nonneg _
  unfold normalized
  positivity

theorem upper (hd : 0 < d) (hn : 0 < n) (h : IsMaximizer w)
    (hw : Polystochastic W) : normalized W n ≤ normalized w n := by
  rw [top_normalized _ hd hn,top_normalized _ hd hn]
  exact mul_le_mul_of_nonneg_left (h.2 _ hw) (Nat.cast_nonneg _)

theorem base_bounds (d : ℕ) : 1/2 ≤ base d ∧ base d ≤ 1 := by
  rw [base]
  split
  · exact ⟨le_trans (by norm_num) (Real.add_one_le_exp _),exp_le_one_iff.mpr (by norm_num)⟩
  norm_num

theorem base_le (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) :
    base d ≤ multiplier w := by
  rw [base,multiplier]
  split
  · exact exp_le_exp.mpr (by linarith [hw.density_le_one hd hn])
  exact le_rfl

theorem target_range (d n : ℕ) : 1/4 ≤ target d n ∧ target d n ≤ 1 := by
  have h₁ : 1/2 ≤ exp (-1/2) := le_trans (by norm_num) (Real.add_one_le_exp _)
  have h₂ : 1/2 ≤ exp (-1/4) := le_trans (by norm_num) (Real.add_one_le_exp _)
  have h₃ : exp (-1/2) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have h₄ : exp (-1/4) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  unfold target
  split_ifs <;> constructor <;> linarith

theorem mix_admissible (hn : 0 < n) (hw : Polystochastic w)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) : Admissible δ (mix w (1-δ)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    rw [mix,sub_sub_cancel]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hδ') (hw.nonneg x)) (by positivity)
  · intro i x
    simp only [mix,sub_sub_cancel,sum_add_distrib,← mul_sum,hw.line,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity),mul_one,sub_add_cancel]
  · intro x
    rw [mix,sub_sub_cancel]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hδ') (hw.nonneg x))

end Noise

end

end PositivePermanents
