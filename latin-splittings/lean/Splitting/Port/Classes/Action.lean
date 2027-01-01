module

/- Adapted from ProperPlex/Classes/Action.lean of the library ProperPlex. -/

public import Splitting.Port.Fourier.Main
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The quadratic action on the Fourier grid -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection

variable {V E : Type} {m : ℕ} {b : Fin m}

/-- The balanced difference of two cell phases, in radians. -/
def d (A : E → Finset V) (θ : Angles b V) (e : E) (i j : Fin m) : ℝ :=
  2 * Real.pi * center (cell A θ e i - cell A θ e j)

/-- Half the weighted sum of squared differences over all ordered pairs. -/
def action (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ) (θ : Angles b V) : ℝ :=
  (∑ e ∈ D, ∑ i, ∑ j, p e i * p e j * d A θ e i j ^ 2) / 2

/-- Total restricted energy of the free colours, in turns. -/
def sumEnergy (A : E → Finset V) (D : Finset E) (θ : Angles b V) : ℝ :=
  ∑ i, restrictedEnergy A D (θ i)

/-- Total squared distance to zero in turns. -/
def distSq [Fintype V] (θ : Angles b V) : ℝ :=
  ∑ i, ∑ v, turnDist (θ i v) ^ 2

@[simp] theorem d_self (A : E → Finset V) (θ : Angles b V) (e : E) (i : Fin m) :
    d A θ e i i = 0 := by simp [d, center]

@[simp] theorem d_zero (A : E → Finset V) (e : E) (i j : Fin m) :
    d A (0 : Angles b V) e i j = 0 := by simp [d, center, cell, cellSum, extend]

@[simp] theorem action_zero (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ) :
    action A D p (0 : Angles b V) = 0 := by simp [action]

theorem d_abs (A : E → Finset V) (θ : Angles b V) (e : E) (i j : Fin m) :
    |d A θ e i j| = 2 * Real.pi * turnDist (cell A θ e i - cell A θ e j) := by
  rw [d, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rfl

theorem d_bound (A : E → Finset V) (θ : Angles b V) (e : E) (i j : Fin m) :
    |d A θ e i j| ≤ Real.pi := by
  rw [d_abs]
  exact (mul_le_mul_of_nonneg_left (turnDist_le_half _) (by positivity : 0 ≤ 2 * Real.pi)).trans_eq
    (by ring)

theorem action_nonneg {p : E → Fin m → ℝ} (hp : ∀ e i, 0 ≤ p e i)
    (A : E → Finset V) (D : Finset E) (θ : Angles b V) : 0 ≤ action A D p θ :=
  div_nonneg (sum_nonneg fun e _ => sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp e i) (hp e j)) (sq_nonneg _)) (by norm_num)

end ProperPlex.Fourier

end
