module

public import NearTransversals.ParityBlocks

@[expose] public section

/-! Evaluation at one for words with an arbitrary bounded frame. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words NearTransversals.Moments

namespace Full

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    {n j : ℕ} {β : ℝ} {a : X → ℂ} {d : X → ℕ}

def evaluate (a : X → ℂ) (d : X → ℕ) := ∏ x, value (a x) (d x)

theorem evaluate_present (a : X → ℂ) (d : X → ℕ) :
    evaluate a d = absentProd a d * ∏ x ∈ present d, value (a x) (d x) := by
  rw [evaluate, ← prod_sdiff (subset_univ (present d)) (f := fun x => value (a x) (d x)),
    absentProd]
  congr 1
  apply prod_congr rfl
  intro i hi
  have he := Nat.eq_zero_of_not_pos (mt mem_present.mpr (mem_sdiff.mp hi).2)
  rw [he, value_zero]

theorem evaluate_le (ha : Amplitude a) (d : X → ℕ) :
    ‖evaluate a d‖ ≤ 32^Words.length d := by
  rw [evaluate_present,norm_mul,norm_prod,show (32:ℝ) = 2*16 by norm_num,mul_pow]
  exact mul_le_mul (ha.absent d) ((prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun x _ => le_add_of_nonneg_left (norm_nonneg _))).trans (ha.product d))
    (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

theorem read_error (ha : Amplitude a) (h : SmallScale n j β) (hd : Words.length d ≤ 3*j) :
    ‖projected n a d - evaluate a d‖ ≤ 24*β^2 * 32^Words.length d := by
  rw [projected_present, evaluate_present, ← mul_sub, norm_mul]
  have he := (affine_error h ((present_le _).trans hd) (fun x => value (a x) (d x))
    (fun x => slope (a x) (d x))).trans
      (mul_le_mul_of_nonneg_left (ha.product d) (by positivity))
  exact (mul_le_mul (ha.absent d) he (norm_nonneg _) (by positivity)).trans_eq (by
    rw [show (32:ℝ)=2*16 by norm_num,mul_pow]
    ring)

theorem read_le (ha : Amplitude a) (h : SmallScale n j β) (hd : Words.length d ≤ 3*j) :
    ‖projected n a d‖ ≤ 32^Words.length d := by
  rw [projected_present, norm_mul, show (32:ℝ)=2*16 by norm_num,mul_pow]
  refine mul_le_mul (ha.absent d) ?_ (norm_nonneg _) (by positivity)
  refine (affine_geometric h ((present_le _).trans hd) _ _).trans ?_
  have hp := h.pos
  exact le_trans (prod_le_prod₀ (fun _ _ => by positivity) (fun x _ =>
    add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.le])) le_rfl))
      (ha.product d)

theorem block_read_error {v : B × X → ℂ} {m : B × X → ℕ}
    (ha : ∀ i, Amplitude (slice v i)) (h : SmallScale n j β) (hd : Words.length m ≤ 3*j) :
    ‖blockWord n v m - evaluate v m‖ ≤
      Fintype.card B * (24*β^2) * 32^Words.length m := by
  have he : evaluate v m = ∏ i, evaluate (slice v i) (slice m i) := by
    simp only [evaluate,Fintype.prod_prod_type,slice]
  rw [blockWord,he,← slice_length,← prod_pow_eq_pow_sum,← card_univ (α := B)]
  exact product_error (by positivity) (fun i => read_le (ha i) h ((slice_le m i).trans hd))
    (fun i => evaluate_le (ha i) _) (fun i => read_error (ha i) h ((slice_le m i).trans hd))

end Full

end

end PerfectCovers
