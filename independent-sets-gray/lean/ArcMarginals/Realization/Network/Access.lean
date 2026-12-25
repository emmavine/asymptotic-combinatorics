module

public import ArcMarginals.Realization.Network.Walk

@[expose] public section

/-!
# Access after removal of the landmarks, deterministic part
-/

set_option linter.unusedSectionVars false

namespace Realization.Network

open Finset Toolbox Realization.System

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ι → ℝ} {R : Finset (ι × ι)} {A : Finset ι}

/-- Mass lost because of a visit to the touched set `D` at some time `j ∈ [1, t)`. -/
noncomputable def loss (P : ι → ι → ℝ) (D A : Finset ι) (t : ℕ) (v : ι) : ℝ :=
  ∑ i ∈ range (t - 1), iterP P (i + 1) (fun w => ind D w * iterP P (t - 1 - i) (ind A) w) v

lemma loss_succ (D A : Finset ι) (t : ℕ) (v : ι) :
    loss P D A (t + 2) v = (∑ y, P v y * (ind D y * iterP P (t + 1) (ind A) y)) +
      ∑ y, P v y * loss P D A (t + 1) y := by
  unfold loss
  simp only [show t + 2 - 1 = t + 1 by omega, show t + 1 - 1 = t by omega]
  rw [sum_range_succ', add_comm]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  change ∑ y, P v y * iterP P (i + 1) (fun w => ind D w * iterP P (t + 1 - (i + 1)) (ind A) w) y = _
  rw [show t + 1 - (i + 1) = t - i by omega]

/-- The free walk loses at most `loss`. -/
lemma free_ge (h0 : ∀ x y, 0 ≤ P x y) (hA : ∀ a ∈ A, a ∉ entries R) :
    ∀ (t : ℕ) (v : ι), v ∉ exits R →
      iterP P (t + 1) (ind A) v - loss P (touchedBy R) A (t + 1) v ≤ iterP (freeW R P) (t + 1) (ind A) v := by
  have f0 := freeW_nonneg (R := R) h0
  have g0 : ∀ j x, 0 ≤ iterP (freeW R P) j (ind A) x := iter_nonneg f0 (ind_nonneg A)
  have l0 : ∀ D t v, 0 ≤ loss P D A t v := fun D t v => sum_nonneg fun i _ =>
    iter_nonneg h0 (fun w => mul_nonneg (ind_nonneg D w) (iter_nonneg h0 (ind_nonneg A) _ w)) _ v
  intro t
  induction t with
  | zero =>
    intro v hv
    have e : iterP (freeW R P) 1 (ind A) v = iterP P 1 (ind A) v := by
      refine sum_congr rfl fun y _ => ?_
      change freeW R P v y * ind A y = P v y * ind A y
      by_cases hy : y ∈ A
      · rw [freeW, if_pos ⟨hv, hA y hy⟩]
      · simp [ind, hy]
    change iterP P 1 (ind A) v - loss P (touchedBy R) A 1 v ≤ iterP (freeW R P) 1 (ind A) v
    rw [e]
    exact sub_le_self _ (l0 _ _ _)
  | succ t ih =>
    intro v hv
    rw [loss_succ, ← sum_add_distrib]
    change (∑ y, P v y * iterP P (t + 1) (ind A) y) - _ ≤ ∑ y, freeW R P v y * iterP (freeW R P) (t + 1) (ind A) y
    rw [← sum_sub_distrib]
    refine sum_le_sum fun y _ => ?_
    have key : iterP P (t + 1) (ind A) y - (ind (touchedBy R) y * iterP P (t + 1) (ind A) y +
        loss P (touchedBy R) A (t + 1) y) ≤
        if y ∈ touchedBy R then 0 else iterP (freeW R P) (t + 1) (ind A) y := by
      by_cases hy : y ∈ touchedBy R
      · rw [if_pos hy, show ind (touchedBy R) y = 1 from if_pos hy]
        linarith [l0 (touchedBy R) (t + 1) y]
      · rw [if_neg hy, show ind (touchedBy R) y = 0 from if_neg hy, zero_mul, zero_add]
        exact ih y fun c => hy (mem_union_left _ c)
    have e : P v y * iterP P (t + 1) (ind A) y - (P v y * (ind (touchedBy R) y * iterP P (t + 1) (ind A) y) +
        P v y * loss P (touchedBy R) A (t + 1) y) = P v y * (iterP P (t + 1) (ind A) y -
          (ind (touchedBy R) y * iterP P (t + 1) (ind A) y + loss P (touchedBy R) A (t + 1) y)) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left key (h0 _ _)).trans ?_
    split_ifs with hy
    · rw [mul_zero]; exact mul_nonneg (f0 _ _) (g0 _ _)
    · rw [freeW, if_pos ⟨hv, fun c => hy (mem_union_right _ c)⟩]

/-- Bound for the lost mass. -/
lemma loss_le (hP : Stoch P) {D : Finset ι} {t J : ℕ} {Cx δ e : ℝ} (hC : 0 ≤ Cx) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (sup : ∀ j, t ≤ 2 * j → j ≤ t → ∀ u, iterP P j (ind A) u ≤ Cx)
    (hD : ∀ u, ∑ y, P u y * ind D y ≤ δ)
    (small : ∀ u, iterP P J (ind A) u ≤ e)
    (clear : ∀ w ∈ D, ∀ i, 1 ≤ i → i < J → iterP P i (ind A) w = 0)
    (v : ι) : loss P D A t v ≤ t * (Cx * δ + e) := by
  have h0 := hP.nonneg
  have each : ∀ i ∈ range (t - 1),
      iterP P (i + 1) (fun w => ind D w * iterP P (t - 1 - i) (ind A) w) v ≤ Cx * δ + e := by
    intro i hi
    rw [mem_range] at hi
    set r := t - 1 - i with hr
    rcases le_or_gt t (2 * r) with c | c
    · -- early visit: `j ≤ t/2`
      have b1 : ∀ w, ind D w * iterP P r (ind A) w ≤ Cx * ind D w := fun w => by
        rw [mul_comm Cx]
        exact mul_le_mul_of_nonneg_left (sup r c (by omega) w) (ind_nonneg D w)
      have b2 : ∀ u, iterP P 1 (fun w => ind D w * iterP P r (ind A) w) u ≤ Cx * δ := fun u => by
        calc ∑ w, P u w * (ind D w * iterP P r (ind A) w) ≤ ∑ w, Cx * (P u w * ind D w) :=
              sum_le_sum fun w _ => (mul_le_mul_of_nonneg_left (b1 w) (h0 _ _)).trans_eq (by ring)
          _ = Cx * ∑ w, P u w * ind D w := by rw [mul_sum]
          _ ≤ Cx * δ := mul_le_mul_of_nonneg_left (hD u) hC
      rw [iter_add _ 1 i v]
      exact (iter_le hP b2 i v).trans (le_add_of_nonneg_right he)
    · have b : ∀ w, ind D w * iterP P r (ind A) w ≤ e := by
        intro w
        by_cases hw : w ∈ D
        · rw [show ind D w = 1 from if_pos hw, one_mul]
          rcases lt_or_ge r J with s | s
          · rw [clear w hw r (by omega) s]; exact he
          · rw [show r = (r - J) + J by omega, iter_add]
            exact iter_le hP small _ _
        · rw [show ind D w = 0 from if_neg hw, zero_mul]; exact he
      exact (iter_le hP b _ _).trans (le_add_of_nonneg_left (mul_nonneg hC hδ))
  have B : (0 : ℝ) ≤ Cx * δ + e := add_nonneg (mul_nonneg hC hδ) he
  refine (sum_le_card_nsmul _ _ _ each).trans ?_
  rw [card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t 1) B

/-- **One-sided access.** -/
lemma access_side (hP : Stoch P) (hA : ∀ a ∈ A, a ∉ entries R) {t J : ℕ} (ht : 1 ≤ t) {c0 Cx δ e : ℝ}
    (hC : 0 ≤ Cx) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (sup : ∀ j, t ≤ 2 * j → j ≤ t → ∀ u, iterP P j (ind A) u ≤ Cx)
    (hD : ∀ u, ∑ y, P u y * ind (touchedBy R) y ≤ δ)
    (small : ∀ u, iterP P J (ind A) u ≤ e)
    (clear : ∀ w ∈ touchedBy R, ∀ i, 1 ≤ i → i < J → iterP P i (ind A) w = 0)
    (v : ι) (hv : v ∉ exits R) (dense : c0 ≤ iterP P t (ind A) v) :
    c0 - t * (Cx * δ + e) ≤ iterP (freeW R P) t (ind A) v := by
  have h := free_ge (R := R) hP.nonneg hA (t - 1) v hv
  rw [Nat.sub_add_cancel ht] at h
  have l := loss_le hP hC hδ he sup hD small clear (D := touchedBy R) v
  linarith

end Realization.Network
