module

/- Adapted from ProperPlex/Gradient/Axes.lean of the library ProperPlex. -/

public import Splitting.Port.Gradient.Base

/-! # Grid steps supported on one letter and one free colour -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m M ρ : ℕ} [NeZero M] {b : Fin m} {A : E → Finset V} {D : Finset E}
    {p : E → Fin m → ℝ} {a z : Domain b V M} {x : Angles b V}

/-- One unit vector in the real coordinate space. -/
def axis (i : Free b) (v : V) : Angles b V :=
  fun j w => if j = i then if w = v then 1 else 0 else 0

/-- One step on the same axis of the grid. -/
def hop (M : ℕ) (i : Free b) (v : V) : Domain b V M :=
  fun t => if t.1 = i then if t.2 = v then 1 else 0 else 0

theorem axis_expansion (x : Angles b V) : (∑ i, ∑ v, x i v • axis i v) = x := by
  funext j w
  simp [sum_apply, axis]

theorem hop_congruent (M : ℕ) [NeZero M] (i : Free b) (v : V) :
    Congruent (angles (hop M i v)) ((1 / (M : ℝ)) • axis i v) := by
  intro j w
  by_cases hj : j = i
  · subst j
    by_cases hw : w = v
    · subst w
      simpa [angles_apply, hop, axis] using
        (coord_cast (x := (1 : ZMod M)) (z := 1) (by simp))
    · simp [angles_apply, hop, axis, hw, Turns.refl]
  · simp [angles_apply, hop, axis, hj, Turns.refl]

theorem hop_distSq (M : ℕ) [NeZero M] (i : Free b) (v : V) :
    distSq (angles (hop M i v)) ≤ 1 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.pos M
  calc
    _ ≤ ∑ j, ∑ w, ((1 / (M : ℝ)) * axis i v j w) ^ 2 := by
      refine sum_le_sum fun j _ => sum_le_sum fun w _ => ?_
      rw [(hop_congruent M i v j w).turnDist_eq]
      exact (pow_le_pow_left₀ (turnDist_nonneg _) (turnDist_le_abs _) 2).trans_eq (sq_abs _)
    _ = (1 / (M : ℝ)) ^ 2 := by simp [axis]
    _ ≤ 1 := pow_le_one₀ (by positivity) (div_le_one_of_le₀ hm (by positivity))

theorem neg_hop_distSq (M : ℕ) [NeZero M] (i : Free b) (v : V) :
    distSq (angles (-hop M i v)) ≤ 1 := by
  refine le_trans (le_of_eq ?_) (hop_distSq M i v)
  refine sum_congr rfl fun j _ => sum_congr rfl fun w _ => ?_
  rw [(angles_neg _ j w).turnDist_eq, Pi.neg_apply, Pi.neg_apply, turnDist_neg]

theorem axis_cell (A : E → Finset V) (i : Free b) (v : V) (e : E) (j : Fin m) :
    cell A (axis i v) e j = if j = i.val then if v ∈ A e then 1 else 0 else 0 := by
  by_cases hj : j = b
  · subst j
    simp [i.property.symm]
  · rw [cell, extend_ne _ hj]
    by_cases he : j = i.val
    · subst j
      simp [cellSum, axis]
    · have hne : (⟨j, hj⟩ : Free b) ≠ i := fun h => he (congrArg Subtype.val h)
      simp [cellSum, axis, hne, he]

theorem axis_increment (A : E → Finset V) (i : Free b) (v : V)
    (e : E) (j l : Fin m) :
    increment A (axis i v) e j l ^ 2 ≤ if v ∈ A e then 64 else 0 := by
  rw [increment_eq, axis_cell, axis_cell]
  have hp : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
  by_cases hv : v ∈ A e <;> by_cases hj : j = i.val <;> by_cases hl : l = i.val <;>
    simp [hv, hj, hl, hp]

theorem axis_bend (hp : ∀ e i, 0 ≤ p e i) (ht : ∀ e, ∑ i, p e i = 1)
    (hr : regular A ρ) (D : Finset E) (i : Free b) (v : V) :
    bend A D p (axis i v) ≤ 64 * ρ := by
  let c (e : E) : ℝ := if v ∈ A e then 64 else 0
  calc
    _ ≤ ∑ e ∈ D, ∑ j, ∑ l, p e j * p e l * c e := by
      exact sum_le_sum fun e _ => sum_le_sum fun j _ => sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (axis_increment A i v e j l) (mul_nonneg (hp e j) (hp e l))
    _ = ∑ e ∈ D, c e := by simp only [← sum_mul, ← mul_sum, ht, mul_one, one_mul]
    _ ≤ ∑ e, c e :=
      sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun e _ _ => by unfold c; split <;> norm_num)
    _ = _ := by
      unfold c
      rw [← sum_filter, sum_const, nsmul_eq_mul, show (univ.filter fun e => v ∈ A e).card = ρ
        from hr v, mul_comm]

end ProperPlex.Fourier

end
