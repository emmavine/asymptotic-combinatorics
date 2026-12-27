module

public import HamRows.Det.Pair

/-!
# `n p = e (1 + O(t / n))` for every history (`StepNear`)

The trace of `Xz` is exactly `1`, and the sum of the squares of its entries is `t / j`; so `LogDet` with one term is sufficient.
-/

@[expose] public section

namespace HamRows.Det

open Finset Equiv Intercalates
open scoped Classical

variable {n : ℕ}

/-- `‖X v‖ ≤ √F2 ‖v‖`. -/
theorem op_F2 (X : Matrix (Fin n) (Fin n) ℝ) {a : ℝ} (a0 : 0 ≤ a) (h : F2 X ≤ a ^ 2) : Op X a := by
  intro v
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg a0 (norm2_nonneg v)) |>.2
  rw [mul_pow, norm2_sq, norm2_sq]
  calc ∑ i, X.mulVec v i ^ 2 ≤ ∑ i, (∑ d, X i d ^ 2) * ∑ d, v d ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        exact sum_mul_sq_le_sq_mul_sq univ (fun d => X i d) v
    _ = F2 X * ∑ d, v d ^ 2 := by rw [← sum_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)

theorem sum_cnt {h : List (Perm (Fin n))} (hh : Rect h) (c : Fin n) : ∑ s, cnt h c s = h.length := by
  have H := isHost_of_rect hh
  simp only [cnt_eq hh]
  have : ∀ s, (if hostG h c s then (0 : ℝ) else 1) = if ¬hostG h c s then 1 else 0 := fun s => by split_ifs <;> simp_all
  rw [sum_congr rfl fun s _ => this s, sum_boole]
  have := H.col c
  unfold fC at this
  exact_mod_cast (by convert this : (univ.filter fun s => ¬hostG h c s).card = h.length)

/-- The trace of `Xz` is one. -/
theorem trace_Xz {h : List (Perm (Fin n))} (hh : Rect h) (hn : 0 < n) (ht : 1000 * h.length ≤ n) {r : ℕ} (hr : r < h.length) :
    (Xz h r).trace = 1 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have tR : 1000 * (h.length : ℝ) ≤ n := by exact_mod_cast ht
  have j0 : 0 < (n : ℝ) - h.length := by linarith
  have e : ∀ c, (Xz h r) c c = (1 - (h.length : ℝ) / n) / ((n : ℝ) - h.length) := by
    intro c
    unfold Xz
    rw [cnt_eq hh, if_neg (row_used hr c)]
  unfold Matrix.trace Matrix.diag
  rw [sum_congr rfl fun c _ => e c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The sum of the squares of the entries. -/
theorem F2_Xz {h : List (Perm (Fin n))} (hh : Rect h) (hn : 0 < n) (ht : 1000 * h.length ≤ n) (r : ℕ) :
    F2 (Xz h r) = h.length / ((n : ℝ) - h.length) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have tR : 1000 * (h.length : ℝ) ≤ n := by exact_mod_cast ht
  have j0 : 0 < (n : ℝ) - h.length := by linarith
  have row : ∀ c, ∑ d, Xz h r c d ^ 2 = (h.length * (1 - (h.length : ℝ) / n)) / ((n : ℝ) - h.length) ^ 2 := by
    intro c
    have e : ∀ d, Xz h r c d ^ 2 = (cnt h c (row h r d) * (1 - 2 * ((h.length : ℝ) / n)) + ((h.length : ℝ) / n) ^ 2) / ((n : ℝ) - h.length) ^ 2 := by
      intro d
      unfold Xz
      rw [div_pow]
      congr 1
      have q : cnt h c (row h r d) ^ 2 = cnt h c (row h r d) := by rw [cnt_eq hh]; split_ifs <;> norm_num
      linear_combination q
    rw [sum_congr rfl fun d _ => e d, ← sum_div, sum_add_distrib, ← sum_mul, Equiv.sum_comp (row h r) fun s => cnt h c s, sum_cnt hh c,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    field_simp; ring
  unfold F2
  rw [sum_congr rfl fun c _ => row c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem stepNear : StepNear := by
  rintro LD ⟨C, n₀, PF⟩
  refine ⟨|C| + 12, max n₀ 1000000, fun n hn h hh ht r hr => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1000000 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have tR : 1000 * (h.length : ℝ) ≤ n := by exact_mod_cast ht
  have t1 : (1 : ℝ) ≤ h.length := by exact_mod_cast (by omega : 1 ≤ h.length)
  have j0 : 0 < (n : ℝ) - h.length := by linarith
  have F := F2_Xz hh (by omega) ht r
  have T := trace_Xz hh (by omega) ht hr
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (h.length : ℝ) / ((n : ℝ) - h.length) := ⟨_, rfl⟩
  rw [← hx] at F
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x1 : x ≤ 2 * (h.length / n) := by
    rw [hx, mul_div_assoc', div_le_div_iff₀ j0 n0]; nlinarith
  have x2 : x ≤ 1 / 4 := by rw [hx, div_le_iff₀ j0]; linarith
  have op : Op (Xz h r) (1 / 2) := op_F2 _ (by norm_num) (by rw [F]; linarith)
  obtain ⟨p, l, -⟩ := LD n (Xz h r) (1 / 2) (by norm_num) le_rfl op
  rw [T] at l
  have l : |Real.log (1 + Xz h r).det - 1| ≤ x := l.trans (le_of_eq F)
  -- the exponential
  have d : |detL h r - Real.exp 1| ≤ 12 * (h.length / n) := by
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log (1 + Xz h r).det - 1 := ⟨_, rfl⟩
    rw [← hy] at l
    have e : detL h r = Real.exp 1 * Real.exp y := by
      rw [← Real.exp_add, hy, add_sub_cancel, Real.exp_log p]; rfl
    have b : |Real.exp y - 1| ≤ 2 * |y| := Real.abs_exp_sub_one_le (l.trans (by linarith))
    have e2 : detL h r - Real.exp 1 = Real.exp 1 * (Real.exp y - 1) := by rw [e]; ring
    rw [e2, abs_mul, abs_of_pos (Real.exp_pos 1)]
    have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have q : (0 : ℝ) ≤ h.length / n := by positivity
    calc Real.exp 1 * |Real.exp y - 1| ≤ 3 * (2 * |y|) := mul_le_mul e3 b (abs_nonneg _) (by norm_num)
      _ ≤ 3 * (2 * (2 * (h.length / n))) := by linarith
      _ ≤ _ := by linarith
  have a := PF n hn0 h hh ht r hr
  have a' : |(n : ℝ) * pH h r - detL h r| ≤ |C| * (h.length / n) := by
    refine a.trans ?_
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ n0.le
    calc C ≤ |C| * 1 := by rw [mul_one]; exact le_abs_self C
      _ ≤ _ := mul_le_mul_of_nonneg_left t1 (abs_nonneg C)
  calc _ = |((n : ℝ) * pH h r - detL h r) + (detL h r - Real.exp 1)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **Proposition 3.1**, without hypothesis. -/
theorem pairFormula : PairFormula := stepPair liu minorSum logDet

/-- **`p = e / n (1 + O(t / n))` for every history**, without hypothesis. -/
theorem pairNear : PairNear := stepNear logDet pairFormula

end HamRows.Det
