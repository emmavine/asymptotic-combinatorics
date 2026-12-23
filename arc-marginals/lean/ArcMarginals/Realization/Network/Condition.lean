module

public import ArcMarginals.Realization.Network.Walk

@[expose] public section

/-!
# Bounding the number of touched points by conditioning
-/

set_option linter.unusedSectionVars false

namespace Realization.Network

open Finset

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

theorem condition_card {q : Ω → ℝ} (q0 : ∀ ω, 0 ≤ q ω) (q1 : ∑ ω, q ω = 1) (D : Ω → Finset ι)
    {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hp : ∀ x, prob q (fun ω => x ∈ D ω) ≤ (n : ℝ) ^ (-(M + 1))) :
    ∃ q' : Ω → ℝ, (∀ ω, 0 ≤ q' ω) ∧ ∑ ω, q' ω = 1 ∧
      (∀ x, prob q' (fun ω => x ∈ D ω) ≤ (n : ℝ) ^ (-M)) ∧
      ∀ ω, q' ω ≠ 0 → q ω ≠ 0 ∧ ((D ω).card : ℝ) ≤ Fintype.card ι * (n : ℝ) ^ (-M) := by
  classical
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set T : ℝ := Fintype.card ι * (n : ℝ) ^ (-M) with hT
  set G : Ω → Prop := fun ω => ((D ω).card : ℝ) ≤ T with hG
  set p : ℝ := ∑ ω, if G ω then q ω else 0 with hpG
  have split : (n : ℝ) ^ (-(M + 1)) = (n : ℝ) ^ (-M) * (n : ℝ)⁻¹ := by
    rw [neg_add, Real.rpow_add n0, Real.rpow_neg_one]
  -- expected number of touched points
  have E : ∑ ω, q ω * ((D ω).card : ℝ) ≤ T * (n : ℝ)⁻¹ := by
    have e : ∑ ω, q ω * ((D ω).card : ℝ) = ∑ x, prob q (fun ω => x ∈ D ω) := by
      unfold prob
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      have c : q ω * ((D ω).card : ℝ) = ∑ x, if x ∈ D ω then q ω else 0 := by
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
      exact c.trans (sum_congr rfl fun x _ => by split_ifs <;> rfl)
    rw [e]
    refine (sum_le_sum fun x _ => hp x).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, split, hT, mul_assoc]
  have half : 1 / 2 ≤ p := by
    have inv : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos n2
    have compl : 1 - p = ∑ ω, if G ω then 0 else q ω := by
      rw [← q1, hpG, ← sum_sub_distrib]
      exact sum_congr rfl fun ω _ => by split_ifs <;> ring
    have bad : 1 - p ≤ 1 / 2 := by
      rcases Nat.eq_zero_or_pos (Fintype.card ι) with z | z
      · have all : ∀ ω, G ω := fun ω => by
          have : (D ω).card = 0 := by
            have := card_le_univ (D ω); omega
          simp only [hG, hT, this, z, Nat.cast_zero, zero_mul, le_refl]
        rw [compl, sum_eq_zero fun ω _ => if_pos (all ω)]
        norm_num
      · have T0 : 0 < T := mul_pos (by exact_mod_cast z) (Real.rpow_pos_of_pos n0 _)
        have markov : (1 - p) * T ≤ ∑ ω, q ω * ((D ω).card : ℝ) := by
          rw [compl, sum_mul]
          refine sum_le_sum fun ω _ => ?_
          split_ifs with g
          · rw [zero_mul]; exact mul_nonneg (q0 ω) (Nat.cast_nonneg _)
          · exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 g)) (q0 ω)
        have h := markov.trans (E.trans_eq (mul_comm _ _))
        exact (le_of_mul_le_mul_right h T0).trans inv
    linarith
  have p0 : 0 < p := by linarith
  refine ⟨fun ω => if G ω then q ω / p else 0, fun ω => ?_, ?_, fun x => ?_, fun ω h => ?_⟩
  · change 0 ≤ if G ω then q ω / p else 0
    split_ifs
    exacts [div_nonneg (q0 ω) p0.le, le_rfl]
  · have e : ∑ ω, (if G ω then q ω / p else 0) = p / p := by
      conv_rhs => arg 1; rw [hpG]
      rw [sum_div]
      exact sum_congr rfl fun ω _ => by split_ifs <;> simp
    rw [e, div_self p0.ne']
  · have le : prob (fun ω => if G ω then q ω / p else 0) (fun ω => x ∈ D ω) ≤
        prob q (fun ω => x ∈ D ω) / p := by
      unfold prob
      rw [sum_div]
      refine sum_le_sum fun ω _ => ?_
      beta_reduce
      split_ifs
      · exact le_rfl
      · exact div_nonneg (q0 ω) p0.le
      · rw [zero_div]
    refine le.trans ?_
    rw [div_le_iff₀ p0]
    refine (hp x).trans ?_
    rw [split]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg n0.le _)
    exact le_trans (by rw [one_div]; exact inv_anti₀ two_pos n2) half
  · change (if G ω then q ω / p else 0) ≠ 0 at h
    split_ifs at h with g
    · exact ⟨fun c => h (by rw [c, zero_div]), g⟩
    · exact absurd rfl h

end Realization.Network
