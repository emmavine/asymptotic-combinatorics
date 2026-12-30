module

public import NearTransversals.FirstRank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Reverse summation of a product of conditional factors

The factors may depend on all preceding outcomes. The proof uses
a swap with one extra coordinate and removes a maximal rank.
-/

namespace NearTransversals.Reveal

open Finset Function

noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]

def swapOutcome (i : I) : ((I → Ω) × Ω) ≃ ((I → Ω) × Ω) :=
  { toFun := fun p => (update p.1 i p.2, p.1 i)
    invFun := fun p => (update p.1 i p.2, p.1 i)
    left_inv := by rintro ⟨x,u⟩; simp [update_idem, update_eq_self]
    right_inv := by rintro ⟨x,u⟩; simp [update_idem, update_eq_self] }

theorem sum_update (i : I) (f : (I → Ω) → ℝ) :
    ∑ x, ∑ u, f (update x i u) = (Fintype.card Ω : ℝ) * ∑ x, f x := by
  have he := (swapOutcome (Ω := Ω) i).sum_comp (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa only [swapOutcome, Equiv.coe_fn_mk, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum] using he

variable {σ : Ranking I} {M : ℝ} {w : I → (I → Ω) → ℝ}

/-- The two conditions concern a single order. -/
structure Sequential (σ : Ranking I) (M : ℝ) (w : I → (I → Ω) → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ w i x
  past : ∀ i j, σ j < σ i → ∀ x u, w j (update x i u) = w j x
  bound : ∀ i x, ∑ u, w i (update x i u) ≤ M

theorem Sequential.erase (h : Sequential σ M w) {s : Finset I}
    {i : I} (hi : i ∈ s) (hm : ∀ j ∈ s, σ j ≤ σ i) :
    (Fintype.card Ω : ℝ) * ∑ x, ∏ j ∈ s, w j x ≤
      M * ∑ x, ∏ j ∈ s.erase i, w j x := by
  rw [← sum_update i (fun x => ∏ j ∈ s, w j x), mul_sum]
  apply sum_le_sum
  intro x _
  have he (u : Ω) : ∏ j ∈ s, w j (update x i u) =
      w i (update x i u) * ∏ j ∈ s.erase i, w j x := by
    rw [← mul_prod_erase s _ hi]
    congr 1
    apply prod_congr rfl
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact h.past i j (lt_of_le_of_ne (hm _ hj') (σ.injective.ne hne)) x u
  simp only [he, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.bound i x) (prod_nonneg fun _ _ => h.nonneg _ _)

theorem Sequential.partial (h : Sequential σ M w) (hm : 0 ≤ M) (s : Finset I) :
    (Fintype.card Ω : ℝ)^s.card * (∑ x, ∏ j ∈ s, w j x) ≤
      M^s.card * (Fintype.card Ω:ℝ)^Fintype.card I := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hp
    · subst s
      simp [Fintype.card_fun]
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image σ hp
    have hu := ih (s.erase i) (erase_ssubset hi)
    have hc : s.card = (s.erase i).card + 1 := (card_erase_add_one hi).symm
    rw [hc, pow_succ, pow_succ M, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (h.erase hi hmax) (by positivity)).trans ?_
    rw [mul_left_comm, mul_comm _ M, mul_assoc M]
    exact mul_le_mul_of_nonneg_left hu hm

theorem Sequential.sum [Nonempty Ω] (h : Sequential σ M w) (hm : 0 ≤ M) :
    ∑ x, ∏ j, w j x ≤ M^Fintype.card I := by
  have he := h.partial hm univ
  rw [card_univ, mul_comm (M^_)] at he
  exact le_of_mul_le_mul_left he (by positivity)

end

end NearTransversals.Reveal
