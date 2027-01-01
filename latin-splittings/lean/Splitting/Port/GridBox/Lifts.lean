module

/- Adapted from ProperPlex/GridBox/Lifts.lean of the library ProperPlex. -/

public import Splitting.Port.GridBox.Translation
public import Splitting.Port.Covariance.Angles

/-! # Exact recovery of the cell angles on a small box -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset Selection Covariance

theorem Turns.center_eq {x y : ℝ} (h : Turns x y) : center x = center y := by
  obtain ⟨k, rfl⟩ := h
  rw [center, center, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

theorem Turns.center_of_small {x y : ℝ} (h : Turns x y) (hy : |y| < 1 / 2) : center x = y := by
  have he := abs_lt.mp hy
  rw [h.center_eq, center, round_eq_zero_iff.mpr ⟨he.1.le, he.2⟩, Int.cast_zero, sub_zero]

namespace Fourier

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m M : ℕ} [NeZero M] {b : Fin m} {A : E → Finset V} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {a g : Domain b V M} {x : Angles b V} {h : ℝ}

/-- The real increment, with no reduction at the cut. -/
def increment (A : E → Finset V) (x : Angles b V) (e : E) (i j : Fin m) : ℝ :=
  radians A x e i - radians A x e j

theorem increment_eq (A : E → Finset V) (x : Angles b V) (e : E) (i j : Fin m) :
    increment A x e i j = 2 * Real.pi * (cell A x e i - cell A x e j) :=
  radians_sub _ _ _ _ _

theorem cell_abs_le (ht : triples A) (hh : 0 ≤ h) (hx : ∀ i v, |x i v| ≤ h)
    (e : E) (i : Fin m) : |cell A x e i| ≤ 3 * h := by
  by_cases hi : i = b
  · subst i
    rw [cell_b, abs_zero]
    positivity
  · rw [cell, extend_ne _ hi, cellSum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun v _ => hx ⟨i, hi⟩ v)).trans_eq ?_)
    rw [sum_const, ht e, nsmul_eq_mul, Nat.cast_ofNat]

theorem cell_diff_le (ht : triples A) (hh : 0 ≤ h) (hx : ∀ i v, |x i v| ≤ h)
    (e : E) (i j : Fin m) : |cell A x e i - cell A x e j| ≤ 6 * h := by
  exact (abs_sub _ _).trans ((add_le_add (cell_abs_le ht hh hx e i)
    (cell_abs_le ht hh hx e j)).trans_eq (by ring))

theorem increment_abs_le (ht : triples A) (hh : 0 ≤ h) (hx : ∀ i v, |x i v| ≤ h)
    (e : E) (i j : Fin m) : |increment A x e i j| ≤ 48 * h := by
  rw [increment_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hp : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
  exact (mul_le_mul hp (cell_diff_le ht hh hx e i j) (abs_nonneg _) (by norm_num)).trans_eq
    (by ring)

theorem GridGauge.sub_cell (hg : GridGauge Γ g) (a : Domain b V M) (e : E) (i : Fin m) :
    Turns (Fourier.cell A (angles a) e i) (Fourier.cell A (angles (a - g)) e i) := by
  refine Turns.trans ?_ ((angles_sub a g).cell A e i).symm
  rw [cell_sub]
  simpa only [sub_zero] using ((Turns.refl (Fourier.cell A (angles a) e i)).sub (hg.cell e i)).symm

theorem GridGauge.center_cell (hg : GridGauge Γ g) (ht : triples A)
    (hh : 0 ≤ h) (hsmall : 3 * h < 1 / 2) (hx : ∀ i v, |angles (a - g) i v| ≤ h)
    (e : E) (i : Fin m) :
    center (Fourier.cell A (angles a) e i) = Fourier.cell A (angles (a - g)) e i :=
  (hg.sub_cell a e i).center_of_small ((cell_abs_le ht hh hx e i).trans_lt hsmall)

theorem GridGauge.d_eq (hg : GridGauge Γ g) (ht : triples A)
    (hh : 0 ≤ h) (hsmall : 6 * h < 1 / 2) (hx : ∀ i v, |angles (a - g) i v| ≤ h)
    (e : E) (i j : Fin m) :
    d A (angles a) e i j = increment A (angles (a - g)) e i j := by
  rw [d, increment_eq, ((hg.sub_cell a e i).sub (hg.sub_cell a e j)).center_of_small
    ((cell_diff_le ht hh hx e i j).trans_lt hsmall)]

theorem GridGauge.integrand_sub {k : Fin m → ℕ} (hg : GridGauge Γ g)
    (hk : ∀ i, ok (k i)) (p : E → Fin m → ℝ) (a : Domain b V M) :
    Fourier.integrand A k p (angles (a - g)) = Fourier.integrand A k p (angles a) := by
  simpa only [sub_add_cancel] using (hg.integrand hk p (a - g)).symm

end Fourier
end ProperPlex
end
