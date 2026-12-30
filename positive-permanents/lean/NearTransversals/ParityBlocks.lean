module

public import NearTransversals.WordBlocks

@[expose] public section

/-! Rounding and comparison to the value at one in a product of blocks. -/

namespace NearTransversals.Reveal

open Finset Words Moments
open scoped BigOperators Classical

noncomputable section

variable {B X : Type*} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    {n N : ℕ} {β : ℝ} {d : B × X → ℕ}

theorem mainTerm_full (d : X → ℕ) : mainTerm d = ∏ x, value 1 (d x) := by
  apply prod_subset (subset_univ (present d))
  intro i _ hi
  have he := Nat.eq_zero_of_not_pos (mt mem_present.mpr hi)
  simp [he]

theorem slice_mainTerm (d : B × X → ℕ) :
    ∏ i, mainTerm (slice d i) = mainTerm d := by
  simp only [mainTerm_full,Fintype.prod_prod_type,slice]

theorem round_sum (d : B × X → ℕ) :
    upHalf (singles d).card ≤ ∑ i, upHalf (singles (slice d i)).card := by
  have he := sum_le_sum (s := univ) (fun i _ =>
    show (singles (slice d i)).card ≤ 2*upHalf (singles (slice d i)).card by
      unfold upHalf; omega)
  rw [slice_card,← mul_sum] at he
  unfold upHalf at *
  omega

theorem block_parity (h : SmallScale n N β) (hd : Words.length d ≤ 3*N) :
    ‖blockWord n (fun _ => 1) d‖ ≤
      (24*β^2)^upHalf (singles d).card * 16^Words.length d := by
  rw [blockWord,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
    parity_bound h ((slice_le d i).trans hd))).trans ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,slice_length]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) h.pay (round_sum d)) (by positivity)

theorem product_error {t : Finset B} {f g : B → ℂ} {b : B → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hf : ∀ i, ‖f i‖ ≤ b i) (hg : ∀ i, ‖g i‖ ≤ b i)
    (he : ∀ i, ‖f i - g i‖ ≤ a*b i) :
    ‖(∏ i ∈ t, f i) - ∏ i ∈ t, g i‖ ≤ t.card * a * ∏ i ∈ t, b i := by
  have hb (i : B) : 0 ≤ b i := (norm_nonneg _).trans (hf i)
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,show f i * (∏ j ∈ t, f j) - g i * (∏ j ∈ t, g j) =
        f i * ((∏ j ∈ t, f j) - ∏ j ∈ t, g j) + (f i - g i) * (∏ j ∈ t, g j) by ring]
    have hu : ‖∏ j ∈ t, g j‖ ≤ ∏ j ∈ t, b j := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) (hb i))
      (mul_le_mul (he i) hu (norm_nonneg _) (mul_nonneg ha (hb i)))).trans_eq (by ring)

theorem block_error (h : SmallScale n N β) (hd : Words.length d ≤ 3*N) :
    ‖blockWord n (fun _ => 1) d - mainTerm d‖ ≤
      Fintype.card B * (24*β^2) * 16^Words.length d := by
  rw [blockWord,← slice_mainTerm,← slice_length,← prod_pow_eq_pow_sum,← card_univ (α := B)]
  refine product_error (by positivity) ?_ (fun _ => mainTerm_le _)
    (fun i => constant_error h ((slice_le d i).trans hd))
  intro i
  exact (parity_bound h ((slice_le d i).trans hd)).trans
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h.pay))

end

end NearTransversals.Reveal
