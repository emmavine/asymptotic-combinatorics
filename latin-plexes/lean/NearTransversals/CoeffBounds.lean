module

public import NearTransversals.CoeffRecurrence

@[expose] public section

/-! A geometric envelope for the principal coefficients and a summable defect. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {n k j : ℕ} {a b : ℝ} {μ : Finset L → ℝ}

def envelope : ℝ := 64^40

theorem envelope_pos : 0 < envelope := by unfold envelope; positivity

theorem SupportLaw.doubled (h : SupportLaw n a b μ) (hk : k ≤ n) (j : ℕ) :
    2^j * majorant μ k j ≤ (64:ℝ)^(min j 40) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [majorant_zero]
  | one =>
    rw [h.majorant_one]
    norm_num
    linarith [(h.rates hk).2.1]
  | more j h0 h1 =>
    have hh := h0.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64)
      (min_le_min_right 40 (Nat.le_succ j)))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < j+2 by positivity)
    calc
      _ = 2^(j+2)*(((j:ℝ)+2)*majorant μ k (j+2)) := by ring
      _ ≤ 2^(j+2)*(6 * majorant μ k (j+1) + 6 * majorant μ k j) :=
        mul_le_mul_of_nonneg_left (h.majorant_step hk j) (by positivity)
      _ = 12*(2^(j+1)*majorant μ k (j+1)) + 24*(2^j*majorant μ k j) := by ring
      _ ≤ 36*(64:ℝ)^min (j+1) 40 := by linarith only [hh,h1]
      _ ≤ _ := by
        by_cases hj : j+2 ≤ 40
        · rw [min_eq_left (show j+1 ≤ 40 by omega),min_eq_left hj,
            pow_succ (64:ℝ) (j+1),← mul_assoc]
          have ht := Nat.cast_nonneg (α := ℝ) j
          nlinarith [mul_nonneg ht (show (0:ℝ) ≤ 64^(j+1) by positivity),
            show (0:ℝ) ≤ 64^(j+1) by positivity]
        · rw [min_eq_right (show 40 ≤ j+1 by omega),min_eq_right (by omega)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 36 ≤ j+2 by omega))
            (by positivity)

theorem SupportLaw.geometric (h : SupportLaw n a b μ) (hk : k ≤ n) (j : ℕ) :
    majorant μ k j ≤ envelope * (1/2:ℝ)^j := by
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  exact (h.doubled hk j).trans (pow_le_pow_right₀ (by norm_num) (min_le_right _ _))

theorem SupportLaw.defect_bound (h : SupportLaw n a b μ) (hk : k ≤ n) (j : ℕ) :
    ‖defect (linearRate n k a) (quadraticRate n k b) (coeff μ k) j‖ ≤
      (684*envelope/n) * ((j+2:ℝ)*(1/2:ℝ)^j) := by
  refine (h.defect_le hk j).trans ?_
  have hu : majorant μ k (j+1) ≤ envelope * (1/2:ℝ)^j :=
    (h.geometric hk (j+1)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)) envelope_pos.le)
  exact (mul_le_mul_of_nonneg_left (add_le_add hu (h.geometric hk j)) (by positivity)).trans_eq
    (by ring)

theorem weighted_geometric (m : ℕ) : ∑ j ∈ range m, (j+2:ℝ)*(1/2:ℝ)^j ≤ 6 := by
  have he : ∑ j ∈ range m, (j+2:ℝ)*(1/2:ℝ)^j =
      6 - (2*(m:ℝ)+6)*(1/2:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [sum_range_succ,ih,pow_succ,Nat.cast_succ]; ring
  exact he.trans_le (sub_le_self _ (by positivity))

end

end NearTransversals.Reveal
