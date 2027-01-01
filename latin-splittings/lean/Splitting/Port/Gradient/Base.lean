module

/- Adapted from ProperPlex/Gradient/Base.lean of the library ProperPlex. -/

public import Splitting.Port.GridBox.Main
public import Splitting.Port.Covariance.Gram

/-! # The real quadratic branch at a grid point -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Covariance

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m M : ℕ} [NeZero M] {b : Fin m} {A : E → Finset V} {D : Finset E}
    {p : E → Fin m → ℝ} {a z : Domain b V M} {θ x : Angles b V}

/-- Linear term of the real quadratic branch of the action. -/
def slope (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (θ x : Angles b V) : ℝ :=
  ∑ e ∈ D, ∑ i, ∑ j, p e i * p e j * d A θ e i j * increment A x e i j

/-- Twice the quadratic term of the same branch. -/
def bend (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (x : Angles b V) : ℝ :=
  ∑ e ∈ D, ∑ i, ∑ j, p e i * p e j * increment A x e i j ^ 2

theorem increment_add (A : E → Finset V) (x y : Angles b V) (e : E) (i j : Fin m) :
    increment A (x + y) e i j = increment A x e i j + increment A y e i j := by
  simp only [increment, radians_add, add_sub_add_comm]

theorem increment_smul (A : E → Finset V) (c : ℝ) (x : Angles b V) (e : E) (i j : Fin m) :
    increment A (c • x) e i j = c * increment A x e i j := by
  simp only [increment, radians_scale, mul_sub]

theorem slope_add (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (θ x y : Angles b V) :
    slope A D p θ (x + y) = slope A D p θ x + slope A D p θ y := by
  simp only [slope, increment_add, mul_add, sum_add_distrib]

theorem slope_smul (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (θ : Angles b V) (c : ℝ) (x : Angles b V) :
    slope A D p θ (c • x) = c * slope A D p θ x := by
  simp only [slope, increment_smul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

def slopeMap (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (θ : Angles b V) : Angles b V →ₗ[ℝ] ℝ where
  toFun := slope A D p θ
  map_add' := slope_add A D p θ
  map_smul' := slope_smul A D p θ

theorem bend_smul (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (c : ℝ) (x : Angles b V) : bend A D p (c • x) = c ^ 2 * bend A D p x := by
  simp only [bend, increment_smul, mul_pow, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- No smoothness at the half turn is needed for this one-sided bound. -/
theorem d_shift_sq (A : E → Finset V) (a : Domain b V M) (hx : Congruent (angles z) x)
    (e : E) (i j : Fin m) :
    d A (angles (a + z)) e i j ^ 2 ≤
      (d A (angles a) e i j + increment A x e i j) ^ 2 := by
  have hc := (angles_add a z).trans ((Congruent.refl _).add hx)
  let t := cell A (angles a) e i - cell A (angles a) e j
  let s := cell A x e i - cell A x e j
  have he : Turns (cell A (angles (a + z)) e i - cell A (angles (a + z)) e j) (center t + s) := by
    refine ((hc.cell A e i).sub (hc.cell A e j)).trans ?_
    rw [cell_add, cell_add, add_sub_add_comm]
    exact (show Turns t (center t) from ⟨round t, by simp [center]⟩).add (Turns.refl s)
  rw [← sq_abs (d A (angles (a + z)) e i j), d_abs, he.turnDist_eq, d, increment_eq, ← mul_add,
    mul_pow (2 * Real.pi), mul_pow (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (turnDist_nonneg _) (turnDist_le_abs _) 2).trans_eq (sq_abs _))
    (sq_nonneg _)

theorem action_shift (hp : ∀ e i, 0 ≤ p e i) (A : E → Finset V) (D : Finset E)
    (a : Domain b V M) (hx : Congruent (angles z) x) :
    action A D p (angles (a + z)) ≤
      action A D p (angles a) + slope A D p (angles a) x + bend A D p x / 2 := by
  have hu : (∑ e ∈ D, ∑ i, ∑ j, p e i * p e j * d A (angles (a + z)) e i j ^ 2) ≤
      (∑ e ∈ D, ∑ i, ∑ j, p e i * p e j *
        (d A (angles a) e i j + increment A x e i j) ^ 2) :=
    sum_le_sum fun e _ => sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (d_shift_sq A a hx e i j) (mul_nonneg (hp e i) (hp e j))
  have he : (∑ e ∈ D, ∑ i, ∑ j, p e i * p e j *
        (d A (angles a) e i j + increment A x e i j) ^ 2) =
      2 * action A D p (angles a) + 2 * slope A D p (angles a) x + bend A D p x := by
    rw [action, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [slope, bend, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he] at hu
  rw [action]
  linarith only [hu]

end ProperPlex.Fourier

end
