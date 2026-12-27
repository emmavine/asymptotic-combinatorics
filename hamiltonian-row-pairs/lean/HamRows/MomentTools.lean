module

public import Variance.BlockUI.Main

/-!
# Four elementary lemmas

Copied from the file `Variance/Moment/Main.lean` of intercalates/lean, which is not needed otherwise.
-/

@[expose] public section

namespace HamRows.MomentTools

open Finset Equiv Intercalates
open Intercalates.Assembly (EU)
open Variance.BlockUI (ovr ovr_nonneg)

variable {n : ℕ}

theorem mean_eq (f : (Fin n → Perm (Fin n)) → ℝ) : mean n f = EU n f := by
  unfold mean EU; rw [smul_eq_mul, inv_mul_eq_div]

theorem EU_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Perm (Fin n)) → ℝ) :
    EU n (fun F => ∑ i ∈ s, f i F) = ∑ i ∈ s, EU n (f i) := by
  unfold EU; rw [sum_comm, smul_sum]

theorem ovr_anti {L L' : ℝ} (h : L ≤ L') (z : ℝ) : ovr L' z ≤ ovr L z := by
  unfold ovr
  split_ifs with a b b
  · exact le_rfl
  · exact absurd (h.trans_lt a) b
  · positivity
  · exact le_rfl

/-- The square of a sum above a level. -/
theorem ovr_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) (L : ℝ) :
    ovr L (∑ i ∈ s, w i) ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, ovr (L / s.card) (w i) := by
  have m0 : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have r0 : 0 ≤ ∑ i ∈ s, ovr (L / s.card) (w i) := sum_nonneg fun _ _ => ovr_nonneg _ _
  by_cases q : L < |∑ i ∈ s, w i|
  swap
  · unfold ovr at r0 ⊢
    rw [if_neg q]; positivity
  obtain ⟨p, hp, mx⟩ := s.exists_max_image (fun i => |w i|) hs
  have le : |∑ i ∈ s, w i| ≤ s.card * |w p| := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ mx).trans (le_of_eq ?_))
    rw [nsmul_eq_mul]
  have big : L / s.card < |w p| := by
    rw [div_lt_iff₀ m0]; linarith
  have one : ovr (L / s.card) (w p) = w p ^ 2 := if_pos big
  have e : ovr L (∑ i ∈ s, w i) = (∑ i ∈ s, w i) ^ 2 := if_pos q
  rw [e, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) le 2).trans ?_
  rw [mul_pow, sq_abs, ← one]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => ovr (L / s.card) (w i))
    (fun i _ => ovr_nonneg _ _) hp) (sq_nonneg _)

end HamRows.MomentTools
