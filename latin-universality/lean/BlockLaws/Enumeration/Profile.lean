module

public import BlockLaws.Enumeration.Skeleton
public import BlockLaws.Model.Mode
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # The exact multinomial count by single-site recolouring -/

@[expose] public section

namespace BlockLaws.Enumeration

open Finset
open Model (move count_b sum_move)
noncomputable section

variable {i n : ℕ} {s : Sizes i} {a b : Colour i}

/-- Double-count a colouring and a position changing from a to b. -/
theorem count_move (n : ℕ) (ha : 0 < s a) (hab : a ≠ b) :
    ((assignments n s).card : ℝ) * s a =
      ((assignments n (move s a b)).card : ℝ) * ((s b : ℝ) + 1) := by
  simpa [Model.Profile, iid] using Model.balance (n := n) (fun _ => 1) ha hab

/-- Only the factors at a and b change, even if the new class at a is empty. -/
theorem factorial_move (ha : 0 < s a) (hab : a ≠ b) :
    (∏ c, ((s c).factorial : ℝ)) * ((s b : ℝ) + 1) =
      (∏ c, ((move s a b c).factorial : ℝ)) * s a := by
  have he (c : Colour i) :
      ((s c).factorial : ℝ) * (if b = c then (s b : ℝ) + 1 else 1) =
        ((move s a b c).factorial : ℝ) * (if a = c then (s a : ℝ) else 1) := by
    by_cases hac : a = c
    · subst c
      have hv : (s a).factorial = s a * (s a - 1).factorial := by
        simpa [Nat.sub_add_cancel ha] using Nat.factorial_succ (s a - 1)
      simp [move, hab.symm, hv, mul_comm]
    by_cases hbc : b = c
    · subst c
      rw [count_b hab, Nat.factorial_succ]
      simp [hab, mul_comm]
    simp [move, hac, hbc]
  simpa only [prod_mul_distrib, prod_ite_eq, mem_univ, if_true] using
    prod_congr (s₁ := univ) rfl (fun c _ => he c)

theorem preserve_product (n : ℕ) (ha : 0 < s a) (hab : a ≠ b) :
    ((assignments n s).card : ℝ) * (∏ c, ((s c).factorial : ℝ)) =
      ((assignments n (move s a b)).card : ℝ) *
        (∏ c, ((move s a b c).factorial : ℝ)) := by
  apply mul_right_cancel₀ (show (s a : ℝ) ≠ 0 by positivity)
  rw [mul_right_comm, count_move n ha hab, mul_assoc, mul_comm ((s b : ℝ) + 1),
    factorial_move ha hab, ← mul_assoc]

/-- At the final profile there is exactly one colouring, including at order zero. -/
theorem concentrated (hs : (∑ c, s c) = n) (hz : ∀ a, a ≠ none → s a = 0) :
    assignments n s = {fun _ => none} ∧ (∏ c, ((s c).factorial : ℝ)) = n.factorial := by
  have hn : s none = n := by
    rw [← hs]
    exact (sum_eq_single_of_mem none (mem_univ _) (fun c _ => hz c)).symm
  constructor
  · ext X
    rw [Model.mem_assignments, mem_singleton]
    constructor
    · intro h
      funext x
      by_contra hx
      have hpos : 0 < countColour X (X x) :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, rfl⟩⟩
      rw [show countColour X = s from h, hz _ hx] at hpos
      exact lt_irrefl _ hpos
    · rintro rfl
      funext c
      by_cases hc : c = none
      · subst c
        simp [countColour, hn]
      · simp [countColour, Ne.symm hc, hz c hc]
  · rw [prod_eq_single_of_mem none (mem_univ _), hn]
    intro c _ hc
    simp [hz c hc]

/-- Successively transfer all letters to the reference colour. -/
theorem profile_product (s : Sizes i) (hs : (∑ c, s c) = n) :
    ((assignments n s).card : ℝ) * (∏ c, ((s c).factorial : ℝ)) = n.factorial := by
  by_cases h : ∃ a, a ≠ none ∧ 0 < s a
  · obtain ⟨a, hne, ha⟩ := h
    exact (preserve_product n ha hne).trans
      (profile_product (move s a none) ((sum_move ha).trans hs))
  · have hz (a) (ha : a ≠ none) : s a = 0 :=
      Nat.eq_zero_of_not_pos fun hp => h ⟨a, ha, hp⟩
    obtain ⟨h₁, h₂⟩ := concentrated hs hz
    simp [h₁, h₂]
termination_by n - s none
decreasing_by
  have hlt : s none < n := by
    have hc : s a ≤ ∑ c ∈ univ.erase none, s c :=
      single_le_sum (fun c _ => Nat.zero_le (s c)) (mem_erase.mpr ⟨hne, mem_univ a⟩)
    rw [← hs, ← sum_erase_add _ _ (mem_univ none)]
    omega
  rw [count_b hne]
  omega

theorem assignments_card (hs : (∑ a, s a) = n) :
    ((assignments n s).card : ℝ) = factor n s := by
  rw [factor, eq_div_iff (product_pos s).ne']
  exact profile_product s hs

end
end BlockLaws.Enumeration
