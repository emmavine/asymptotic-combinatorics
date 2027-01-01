module

public import BlockLaws.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace BlockLaws

open Finset

variable {n D i j k : ℕ}

noncomputable section


theorem scale_ge (hn : 0 < n) : 1 ≤ scale n := by
  exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem scale_pos (hn : 0 < n) : 0 < scale n := zero_lt_one.trans_le (scale_ge hn)

theorem scale_full (n : ℕ) : scale n ^ 160 = (n : ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem scale_sqrt (n : ℕ) : scale n ^ 80 = Real.sqrt n := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
  norm_num

theorem scale_colours (n : ℕ) : scale n ^ 4 = (n : ℝ) ^ (1 / 40 : ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem scale_error (n : ℕ) : scale n ^ 20 = (n : ℝ) ^ (1 / 8 : ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem scale_cut {t : ℝ} (ht : 0 ≤ t) (hn : t ^ 160 ≤ (n : ℝ)) : t ≤ scale n := by
  have hh := Real.rpow_le_rpow (pow_nonneg ht 160) hn (show (0:ℝ) ≤ 1 / 160 by norm_num)
  rw [← Real.rpow_natCast_mul ht] at hh
  norm_num at hh
  exact hh

theorem count_sum (X : Paint n i) : ∑ a, countColour X a = n := by
  simpa [countColour, sum_const] using
    (sum_fiberwise univ X (fun _ => (1 : ℕ)))

theorem count_le (X : Paint n i) (a : Colour i) : countColour X a ≤ n :=
  (card_filter_le _ _).trans (by simp)

theorem Valid.law {s : Sizes i} (hs : Valid n s) (hn : 0 < n) : IsLaw (prob n s) := by
  refine ⟨fun a => by unfold prob; positivity, ?_⟩
  simp only [prob, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, hs.2.1]
  exact mul_inv_cancel₀ (by positivity)

theorem Valid.positive {s : Sizes i} (hs : Valid n s) (hn : 0 < n) (a : Colour i) :
    0 < prob n s a :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (hs.2.2 a)) (pow_nonneg (scale_pos hn).le _)

theorem Valid.card {s : Sizes i} (hs : Valid n s) (hn : 0 < n) :
    (i : ℝ)+1 ≤ scale n ^ 4 := by
  have hu := sum_le_sum (s := univ) (fun a _ => hs.2.2 a)
  rw [← mul_sum, (hs.law hn).2, mul_one] at hu
  simpa [Colour, Fintype.card_option] using hu

theorem Valid.dim {s : Sizes i} (hs : Valid n s) (hn : 0 < n) : (i : ℝ) ≤ scale n ^ 4 :=
  (le_add_of_nonneg_right zero_le_one).trans (hs.card hn)

theorem IsLaw.le_one {α : Type} [Fintype α] {p : α → ℝ} (hp : IsLaw p) (a : α) : p a ≤ 1 := by
  exact (single_le_sum (f := p) (fun b _ => hp.1 b) (mem_univ a)).trans_eq hp.2

theorem IsLaw.samples {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {p : β → ℝ} (hp : IsLaw p) :
    IsLaw (iid (α := α) p) := by
  classical
  refine ⟨fun X => prod_nonneg fun a _ => hp.1 (X a), ?_⟩
  have h := Fintype.prod_sum (κ := fun _ : α => β) (fun _ b => p b)
  unfold iid
  rw [← h]
  simp [hp.2]

theorem iid_fibres (p : Colour i → ℝ) (X : Paint n i) :
    iid p X = ∏ a, p a ^ countColour X a := by
  unfold iid
  rw [← prod_fiberwise univ X (fun x => p (X x))]
  apply prod_congr rfl
  intro a _
  rw [countColour, ← prod_const]
  exact prod_congr rfl (fun x hx => congrArg p (mem_filter.mp hx).2)

theorem Valid.weight_eq {s : Sizes i} (_hs : Valid n s) {X : Paint n i}
    (hX : Fits s X) : iid (prob n s) X = ∏ a, prob n s a ^ s a := by
  rw [iid_fibres, show countColour X = s from hX]


end
end BlockLaws
