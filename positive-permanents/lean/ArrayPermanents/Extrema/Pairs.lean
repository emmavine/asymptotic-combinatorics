module

public import ArrayPermanents.Analytic

@[expose] public section

/-! Bonferroni inequalities for weighted visits to a finite set. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {X : Type*} [DecidableEq X]

def pairSum (f : X → ℝ) (S : Finset X) : ℝ :=
  ∑ x ∈ S, f x * ∑ y ∈ S.erase x, f y

theorem pair_nonneg {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (S : Finset X) :
    0 ≤ pairSum f S :=
  sum_nonneg fun x _ => mul_nonneg (hf _) (sum_nonneg fun _ _ => hf _)

theorem pair_eq (f : X → ℝ) (S : Finset X) :
    pairSum f S = (∑ x ∈ S, f x)^2 - ∑ x ∈ S, f x ^ 2 := by
  rw [sq,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun x hx => by rw [sum_erase_eq_sub hx,mul_sub,sq]

theorem pair_insert (f : X → ℝ) (S : Finset X) {x : X} (hx : x ∉ S) :
    pairSum f (insert x S) = pairSum f S + 2*f x * ∑ y ∈ S, f y := by
  rw [pair_eq,pair_eq,sum_insert hx,sum_insert hx]
  ring

theorem product_bracket (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) (S : Finset X) :
    1 ≤ (∏ x ∈ S, (1-f x)) + ∑ x ∈ S, f x ∧
    (∏ x ∈ S, (1-f x)) + ∑ x ∈ S, f x ≤ 1 + pairSum f S := by
  induction S using Finset.induction_on with
  | empty => simp [pairSum]
  | @insert x S hx ih =>
    rw [prod_insert hx,sum_insert hx,pair_insert _ _ hx]
    have hprod : ∏ y ∈ S, (1-f y) ≤ 1 :=
      prod_le_one₀ (fun y _ => sub_nonneg.mpr (hu y)) (fun y _ => sub_le_self _ (hf y))
    have hsum : 0 ≤ ∑ y ∈ S, f y := sum_nonneg fun y _ => hf y
    constructor
    · nlinarith [ih.1,mul_le_mul_of_nonneg_left hprod (hf x)]
    · nlinarith [ih.2,mul_le_mul_of_nonneg_left ih.1 (hf x),mul_nonneg (hf x) hsum]

theorem one_le_pairs_of_two {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {S : Finset X}
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hne : y ≠ x) (hfx : f x = 1) (hfy : f y = 1) :
    1 ≤ pairSum f S := by
  rw [pairSum]
  refine le_trans ?_ (single_le_sum (f:=fun a => f a * ∑ b ∈ S.erase a, f b)
    (fun a _ => mul_nonneg (hf a) (sum_nonneg fun b _ => hf b)) hx)
  rw [hfx,one_mul,← hfy]
  exact single_le_sum (fun b _ => hf b) (mem_erase.mpr ⟨hne,hy⟩)

end

end ArrayPermanents.Extrema
