module

public import Groups.Freedman.Main
public import Schedules.Lemma5B

/-!
# Many coupled coordinates and a stopping time

Finitely many functions `Y y` of the history of a finite process. As long as all of them have stayed within `δ` of their initial
values (`Gd`), the drift of each one is at most `r_j (z + e)`, where `z` bounds the present deviation of all of them. Then all
of them stay within `δ` until the time `N`, except with the small probability given by Freedman's inequality.
-/

@[expose] public section

namespace Groups.Coup

open Finset Schedules

variable {α κ : Type} [Fintype α] [Fintype κ]

/-- All the coordinates have stayed within `δ` of their initial values. -/
def Gd (Y : κ → List α → ℝ) (δ : ℝ) (h : List α) : Prop := ∀ i ≤ h.length, ∀ y, |Y y (h.take i) - Y y []| ≤ δ

theorem Gd.take {Y : κ → List α → ℝ} {δ : ℝ} {h : List α} (g : Gd Y δ h) (j : ℕ) : Gd Y δ (h.take j) := by
  intro i hi y
  rw [List.length_take] at hi
  rw [List.take_take, min_eq_left (hi.trans (min_le_left _ _))]
  exact g i (hi.trans (min_le_right _ _)) y

section

variable (K : Kern α) (Y : κ → List α → ℝ) (δ : ℝ)

open scoped Classical in
/-- The centred increments, stopped when a coordinate leaves its interval. -/
noncomputable def inc (y : κ) (h : List α) (a : α) : ℝ :=
  if Gd Y δ h then Y y (h ++ [a]) - K.mean (fun a => Y y (h ++ [a])) h else 0

theorem mean_inc (y : κ) (h : List α) : K.mean (inc K Y δ y h) h = 0 := by
  unfold inc
  split_ifs
  · rw [K.mean_sub, K.mean_const, sub_self]
  · exact K.mean_const 0 h

/-- The bounds of the accumulated drift. -/
noncomputable def acc (r : ℕ → ℝ) (lam e : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => acc r lam e j + r j * (lam + acc r lam e j + e)

variable {r : ℕ → ℝ} {lam e : ℝ}

theorem acc_nonneg (r0 : ∀ j, 0 ≤ r j) (l0 : 0 ≤ lam) (e0 : 0 ≤ e) (j : ℕ) : 0 ≤ acc r lam e j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact add_nonneg ih (mul_nonneg (r0 j) (by linarith))

theorem acc_le (r0 : ∀ j, 0 ≤ r j) (l0 : 0 ≤ lam) (e0 : 0 ≤ e) (j : ℕ) :
    lam + e + acc r lam e j ≤ (lam + e) * Real.exp (∑ k ∈ range j, r k) := by
  induction j with
  | zero => simp [acc]
  | succ j ih =>
    have a := acc_nonneg r0 l0 e0 j
    rw [sum_range_succ, Real.exp_add, ← mul_assoc]
    calc lam + e + acc r lam e (j + 1) = (lam + e + acc r lam e j) * (1 + r j) := by simp only [acc]; ring
      _ ≤ (lam + e) * Real.exp (∑ k ∈ range j, r k) * Real.exp (r j) :=
        mul_le_mul ih (by linarith [Real.add_one_le_exp (r j)]) (by linarith [r0 j]) (by positivity)

theorem acc_mono (r0 : ∀ j, 0 ≤ r j) (l0 : 0 ≤ lam) (e0 : 0 ≤ e) {i j : ℕ} (h : i ≤ j) : acc r lam e i ≤ acc r lam e j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_add_of_nonneg_right (mul_nonneg (r0 _) (by linarith [acc_nonneg r0 l0 e0 (r := r) ‹ℕ›])))

variable {N : ℕ}

/-- **The deterministic part**: if all the martingales are small at all times, no coordinate leaves its interval. -/
theorem gd_of_small (r0 : ∀ j, 0 ≤ r j) (l0 : 0 ≤ lam) (e0 : 0 ≤ e) (hδ : (lam + e) * Real.exp (∑ k ∈ range N, r k) ≤ δ)
    (drift : ∀ h : List α, h.length < N → Gd Y δ h → ∀ z, 0 ≤ z → (∀ y, |Y y h - Y y []| ≤ z) → ∀ y,
      |K.mean (fun a => Y y (h ++ [a])) h - Y y h| ≤ r h.length * (z + e))
    {h : List α} (hh : h.length = N) (small : ∀ y, ∀ j ≤ N, |pathSum (inc K Y δ y) (h.take j)| ≤ lam) : Gd Y δ h := by
  have key : ∀ j ≤ N, Gd Y δ (h.take j) ∧ ∀ y, |Y y (h.take j) - Y y [] - pathSum (inc K Y δ y) (h.take j)| ≤ acc r lam e j := by
    intro j
    induction j with
    | zero =>
      intro _
      have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
      refine ⟨fun i _ y => by simpa using δ0, fun y => by simp [acc]⟩
    | succ j ih =>
      intro hj
      obtain ⟨g, b⟩ := ih (by omega)
      have hl : (h.take j).length = j := by rw [List.length_take, hh]; omega
      have hjl : j < h.length := by omega
      have e1 : h.take (j + 1) = h.take j ++ [h[j]] := by rw [List.take_succ_eq_append_getElem hjl]
      have now : ∀ y, |Y y (h.take j) - Y y []| ≤ lam + acc r lam e j := by
        intro y
        have a1 := abs_le.1 (b y)
        have a2 := abs_le.1 (small y j (by omega))
        rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      have d := drift (h.take j) (by rw [hl]; omega) g (lam + acc r lam e j) (by linarith [acc_nonneg r0 l0 e0 (r := r) j]) now
      rw [hl] at d
      have next : ∀ y, |Y y (h.take (j + 1)) - Y y [] - pathSum (inc K Y δ y) (h.take (j + 1))| ≤ acc r lam e (j + 1) := by
        intro y
        have a1 := abs_le.1 (b y)
        have a2 := abs_le.1 (d y)
        rw [e1, pathSum_append]
        have e2 : inc K Y δ y (h.take j) h[j] =
            Y y (h.take j ++ [h[j]]) - K.mean (fun a => Y y (h.take j ++ [a])) (h.take j) := by
          unfold inc; rw [if_pos g]
        rw [e2]
        simp only [acc]
        rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      refine ⟨fun i hi y => ?_, next⟩
      rw [List.length_take, hh, min_eq_left hj] at hi
      rcases Nat.lt_or_ge i (j + 1) with c | c
      · have : (h.take (j + 1)).take i = (h.take j).take i := by
          rw [List.take_take, List.take_take, min_eq_left (by omega), min_eq_left (by omega)]
        rw [this]
        exact g i (by rw [hl]; omega) y
      · have hi' : i = j + 1 := by omega
        rw [hi', List.take_take, min_self]
        have a1 := abs_le.1 (next y)
        have a2 := abs_le.1 (small y (j + 1) hj)
        have a3 := acc_le r0 l0 e0 (r := r) (j + 1)
        have a4 : (lam + e) * Real.exp (∑ k ∈ range (j + 1), r k) ≤ (lam + e) * Real.exp (∑ k ∈ range N, r k) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sum_le_sum_of_subset_of_nonneg (range_mono hj) fun k _ _ => r0 k))
            (by linarith)
        rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have := (key N le_rfl).1
  rwa [List.take_of_length_le hh.le] at this

/-- **All the coordinates stay in their intervals.** -/
theorem coupled {B W : ℝ} (hB : 0 < B) (hW : 0 < W) (l0 : 0 ≤ lam) (e0 : 0 ≤ e) (r0 : ∀ j, 0 ≤ r j)
    (hδ : (lam + e) * Real.exp (∑ k ∈ range N, r k) ≤ δ)
    (drift : ∀ h : List α, h.length < N → Gd Y δ h → ∀ z, 0 ≤ z → (∀ y, |Y y h - Y y []| ≤ z) → ∀ y,
      |K.mean (fun a => Y y (h ++ [a])) h - Y y h| ≤ r h.length * (z + e))
    (jump : ∀ h : List α, h.length < N → Gd Y δ h → ∀ y a, K.p h a ≠ 0 →
      |Y y (h ++ [a]) - K.mean (fun a => Y y (h ++ [a])) h| ≤ B)
    (v : ℕ → ℝ) (v0 : ∀ j, 0 ≤ v j) (hv : ∑ j ∈ range N, v j ≤ W)
    (var : ∀ h : List α, h.length < N → Gd Y δ h → ∀ y,
      K.mean (fun a => (Y y (h ++ [a]) - K.mean (fun a => Y y (h ++ [a])) h) ^ 2) h ≤ v h.length) :
    K.pr N (fun h => ¬Gd Y δ h) ≤ Fintype.card κ * (N + 1) * (2 * Real.exp (-min (lam ^ 2 / (4 * W)) (lam / (2 * B)))) := by
  classical
  -- one coordinate, one time
  have one : ∀ y, ∀ j ≤ N, K.pr N (fun h => lam ≤ |pathSum (inc K Y δ y) (h.take j)|) ≤
      2 * Real.exp (-min (lam ^ 2 / (4 * W)) (lam / (2 * B))) := by
    intro y j hj
    rw [pr_take K hj fun h => lam ≤ |pathSum (inc K Y δ y) h|]
    refine Freed.freedman α K j (inc K Y δ y) B W lam hB hW l0 (fun h _ => mean_inc K Y δ y h) (fun h a hh ha => ?_)
      (fun h hh => ?_)
    · unfold inc
      split_ifs with g
      · exact jump h (by omega) g y a ha
      · rw [abs_zero]; exact hB.le
    · refine le_trans (le_trans (sum_le_sum fun t ht => ?_) (sum_le_sum_of_subset_of_nonneg (range_mono hj) fun k _ _ => v0 k)) hv
      have ht := mem_range.1 ht
      have hl : (h.take t).length = t := by rw [List.length_take, hh]; omega
      by_cases g : Gd Y δ (h.take t)
      · have := var (h.take t) (by rw [hl]; omega) g y
        rw [hl] at this
        simpa only [inc, if_pos g] using this
      · simp only [inc, if_neg g]
        rw [zero_pow two_ne_zero, K.mean_const]; exact v0 t
  refine (pr_exists_le K ((univ : Finset κ) ×ˢ range (N + 1)) N
    (fun i h => lam ≤ |pathSum (inc K Y δ i.1) (h.take i.2)|) _ fun h hh bad => ?_).trans ?_
  · by_contra q
    push Not at q
    refine bad (gd_of_small K Y δ r0 l0 e0 hδ drift hh fun y j hj => (q (y, j) (mem_product.2 ⟨mem_univ _, ?_⟩)).le)
    exact mem_range.2 (by omega)
  · refine (sum_le_sum fun i hi => one i.1 i.2 (by have := mem_range.1 (mem_product.1 hi).2; omega)).trans (le_of_eq ?_)
    rw [sum_const, card_product, card_univ, card_range, nsmul_eq_mul]
    push_cast; ring

end

end Groups.Coup
