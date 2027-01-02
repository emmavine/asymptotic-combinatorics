module

public import Duplex.Weights.Perron

@[expose] public section

/-!
# Hot letters and centres

A letter is hot for a Perron weight if the mean of the weight at the letter is at least `10^(-30)`. At least `0.34 n^2` cells of
the set have three hot letters. Also, many cells of the set have a value which is not much larger than the mean value.
-/

namespace Duplex.Weights
open Finset ProperPlex Duplex.Dense

noncomputable section

variable {n : ℕ} {L : Square n} {P : Finset (Cell n)} {w : Cell n → ℝ} {Λ : ℝ}

/-- The letters at which the mean is not very small. -/
def hotSet (L : Square n) (w : Cell n → ℝ) : Finset (Letter n) := {v | 1 / 10 ^ 30 ≤ mean L w v}

theorem mem_hotSet {v : Letter n} : v ∈ hotSet L w ↔ 1 / 10 ^ 30 ≤ mean L w v := by simp [hotSet]

namespace Perron

/-- If the cells of `P` have active letters, then the hot letters are active. -/
theorem hot_sub (h : Perron L P w Λ) {act : Finset (Letter n)} (hP : ∀ e ∈ P, latin L e ⊆ act) : hotSet L w ⊆ act := by
  intro v hv
  by_contra h1
  have h2 : mean L w v = 0 := by
    rw [mean, sums_univ, sum_eq_zero, zero_div]
    exact fun e he => h.off e fun he' => h1 (hP e he' (mem_filter.mp he).2)
  rw [mem_hotSet, h2] at hv
  norm_num at hv

/-- The density at a cell which contains a hot letter. -/
theorem half_hot (h : Perron L P w Λ) (hL : Duplex.IsLatin L) (hn : 0 < n) (hP : NearHalf P) {e : Cell n}
    (he : ¬ Disjoint (latin L e) (hotSet L w)) : 1 / (7 * 10 ^ 30) ≤ half L w e := by
  obtain ⟨v, h1, h2⟩ := not_disjoint_iff.mp he
  have h3 : mean L w v ≤ cellSum (latin L) (mean L w) e := single_le_sum (fun u _ => h.mean_nonneg u) h1
  have h4 := h.cell_le_half hL hn hP e
  have h5 := mem_hotSet.mp h2
  norm_num at h5 ⊢
  linarith

/-- The density at a cell without hot letter. -/
theorem half_cold (h : Perron L P w Λ) (hn : 0 < n) {e : Cell n} (he : Disjoint (latin L e) (hotSet L w)) :
    half L w e ≤ 1.5 / 10 ^ 30 := by
  refine (h.half_le' hn e).trans ?_
  have h1 : cellSum (latin L) (mean L w) e ≤ ∑ _v ∈ latin L e, (1 / 10 ^ 30 : ℝ) := sum_le_sum fun v hv => by
    have h2 : v ∉ hotSet L w := disjoint_left.mp he hv
    rw [mem_hotSet, not_le] at h2
    exact h2.le
  rw [sum_const, three, nsmul_eq_mul] at h1
  norm_num at h1 ⊢
  linarith

/-- **Many cells of `P` have three hot letters.** -/
theorem card_hot (h : Perron L P w Λ) (hL : Duplex.IsLatin L) (hn : 0 < n) (hP : NearHalf P) :
    0.34 * (n : ℝ) ^ 2 ≤ #{e ∈ P | latin L e ⊆ hotSet L w} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s : Finset (Cell n) := {e ∈ P | latin L e ⊆ hotSet L w} with hs
  have h1 : ∑ e ∈ sᶜ, w e ≤ 3 / 10 ^ 30 * n ^ 2 := by
    calc _ ≤ ∑ e, w e * ∑ v ∈ latin L e, (if v ∈ hotSet L w then (0 : ℝ) else 1) := by
          refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ sᶜ) fun e _ _ =>
            mul_nonneg (h.nonneg e) (sum_nonneg fun _ _ => by split_ifs <;> norm_num))
          by_cases he' : e ∈ P
          · have h2 : ¬ latin L e ⊆ hotSet L w := fun h3 => mem_compl.mp he (mem_filter.mpr ⟨he', h3⟩)
            obtain ⟨v, h3, h4⟩ := not_subset.mp h2
            refine le_mul_of_one_le_right (h.nonneg e) ?_
            refine le_trans (by rw [if_neg h4]) (single_le_sum (f := fun v => if v ∈ hotSet L w then (0 : ℝ) else 1)
              (fun _ _ => by split_ifs <;> norm_num) h3)
          · rw [h.off e he', zero_mul]
      _ = ∑ v, (if v ∈ hotSet L w then (0 : ℝ) else 1) * (n * mean L w v) := by
          refine (pairing (L := L) univ w fun v => if v ∈ hotSet L w then (0 : ℝ) else 1).symm.trans ?_
          exact sum_congr rfl fun v _ => by rw [sums_univ, star_eq w hn]
      _ ≤ ∑ _v : Letter n, n * (1 / 10 ^ 30 : ℝ) := by
          refine sum_le_sum fun v _ => ?_
          split_ifs with hv
          · rw [zero_mul]
            positivity
          · rw [mem_hotSet, not_le] at hv
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left hv.le hn'.le
      _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, card_letters_real]
          ring
  have h2 := sum_add_sum_compl s w
  rw [h.total] at h2
  have h3 : (1 - 3 / 10 ^ 30) * (n : ℝ) ^ 2 ≤ ∑ e ∈ s, w e := by linarith
  have h4 := sq_sum_le_card_mul_sum_sq (s := s) (f := w)
  have h5 : ∑ e ∈ s, w e ^ 2 ≤ 2.7 * (n : ℝ) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _).trans (h.second hL hn hP)
  have h6 := pow_le_pow_left₀ (by positivity) h3 2
  have h7 := h6.trans (h4.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)))
  have h8 : (n : ℝ) ^ 2 * ((1 - 3 / 10 ^ 30) ^ 2 * n ^ 2) ≤ n ^ 2 * (#s * 2.7) := by linarith
  have h9 := le_of_mul_le_mul_left h8 (by positivity)
  have h10 : 0 < (n : ℝ) ^ 2 := by positivity
  norm_num at h9 ⊢
  linarith

/-- **Centres.** The function `y` is at most zero on `P`. Many cells of `P` have a value `-n^2 y` at most the mean plus `δ`. -/
theorem card_centres (h : Perron L P w Λ) (hL : Duplex.IsLatin L) (hn : 0 < n) (hP : NearHalf P) {y : Cell n → ℝ}
    (hy : ∀ e ∈ P, y e ≤ 0) (h1 : ∑ e, |y e| = 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ / 90 * (n : ℝ) ^ 2 ≤ #{e ∈ P | -(n ^ 2 * y e) ≤ -(∑ a, w a * y a) + δ} := by
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  set A := -(∑ a, w a * y a) with hA
  set s : Finset (Cell n) := {e ∈ P | -(n ^ 2 * y e) ≤ A + δ} with hs
  have hA0 : 0 ≤ A := by
    rw [hA, ← sum_neg_distrib]
    refine sum_nonneg fun e _ => ?_
    by_cases he : e ∈ P
    · nlinarith [h.nonneg e, hy e he]
    · simp [h.off e he]
  have hA1 : A ≤ 8.0003 := by
    calc A ≤ ∑ e, 8.0003 * |y e| := by
          rw [hA, ← sum_neg_distrib]
          refine sum_le_sum fun e _ => ?_
          rw [← mul_neg]
          exact (mul_le_mul_of_nonneg_left (neg_le_abs (y e)) (h.nonneg e)).trans
            (mul_le_mul_of_nonneg_right (h.le hL hn hP e) (abs_nonneg _))
      _ = _ := by rw [← mul_sum, h1, mul_one]
  have h2 : (A + δ) * ∑ e ∈ sᶜ, w e ≤ n ^ 2 * A := by
    calc _ ≤ ∑ e ∈ sᶜ, w e * -(n ^ 2 * y e) := by
          rw [mul_sum]
          refine sum_le_sum fun e he => ?_
          by_cases he' : e ∈ P
          · have h3 : A + δ < -(n ^ 2 * y e) := by
              by_contra! h3
              exact mem_compl.mp he (mem_filter.mpr ⟨he', h3⟩)
            nlinarith [h.nonneg e]
          · simp [h.off e he']
      _ ≤ ∑ e, w e * -(n ^ 2 * y e) := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => ?_
          by_cases he' : e ∈ P
          · exact mul_nonneg (h.nonneg e) (by nlinarith [hy e he'])
          · simp [h.off e he']
      _ = _ := by
          rw [hA, ← sum_neg_distrib, mul_sum]
          exact sum_congr rfl fun _ _ => by ring
  have h3 := sum_add_sum_compl s w
  rw [h.total] at h3
  have h4 : ∑ e ∈ s, w e ≤ #s * 8.0003 := by
    refine (sum_le_sum fun e _ => h.le hL hn hP e).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  have h5 : δ * n ^ 2 ≤ (A + δ) * ∑ e ∈ s, w e := by
    have : ∑ e ∈ s, w e = n ^ 2 - ∑ e ∈ sᶜ, w e := by linarith
    rw [this]
    linarith
  have h6 : (A + δ) * ∑ e ∈ s, w e ≤ 9.0003 * (#s * 8.0003) :=
    mul_le_mul (by linarith) h4 (sum_nonneg fun _ _ => h.nonneg _) (by norm_num)
  have h7 : (0 : ℝ) ≤ #s := Nat.cast_nonneg _
  linarith

end Perron

end

end Duplex.Weights
