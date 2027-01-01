module

public import BlockLaws.Tilt.Statement
public import BlockLaws.Covariance.Observations

/-!
# Cube inclusion and the cost of a colour deviation
-/

@[expose] public section

namespace BlockLaws.Tilt
open Finset Matrix
noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {p : Colour i → ℝ}
  {q : Colour j → ℝ} {r : Colour k → ℝ} {h K H : ℝ}

/-- The two widths suffice to put the joint ellipsoid inside the inversion cube. -/
theorem joint_cube (b : Covariance.Bounds A p q r h K) (hH : 1 ≤ H)
    (hblock : K * h ^ 3 * H / n ≤ Real.pi)
    (hmargin : K * h * H / Real.sqrt n ≤ Real.pi) :
    {x | Gaussian.q (joint n (covariance A p q r) r) x ≤ H ^ 2} ⊆
      Gaussian.cube (Coord D i j k) := by
  intro x hx
  have he (a : Coord D i j k) : |x a| ≤ Real.pi := by
    rcases a with a | a
    · exact (b.block_coord hH x hx a).trans hblock
    · exact (b.margin_coord hH x hx a).trans hmargin
  exact ⟨fun a => (abs_le.mp (he a)).1, fun a => (abs_le.mp (he a)).2⟩

/-- Only one width is needed for the margin ellipsoid. -/
theorem margin_cube (b : Covariance.Bounds A p q r h K) (hH : 1 ≤ H)
    (hmargin : K * h * H / Real.sqrt n ≤ Real.pi) :
    {x | Gaussian.q ((n : ℝ) • marginCov r) x ≤ H ^ 2} ⊆ Gaussian.cube (Fin k) := by
  intro x hx
  have he (a : Fin k) : |x a| ≤ Real.pi := (b.single_coord hH x hx a).trans hmargin
  exact ⟨fun a => (abs_le.mp (he a)).1, fun a => (abs_le.mp (he a)).2⟩

/-- A deviation is the difference of a partial unit vector and the vector
of probabilities of non-reference colours. -/
theorem dev_sum_abs (hr : IsLaw r) (c : Colour k) : (∑ a, |dev r c a|) ≤ 2 := by
  have hp : (∑ a, r (some a)) ≤ 1 := by
    have hu := hr.2
    rw [Fintype.sum_option] at hu
    linarith [hr.1 none]
  have hi : (∑ a : Fin k, |hit c (some a)|) ≤ 1 := by
    cases c <;> simp [hit, apply_ite abs]
  calc
    _ ≤ ∑ a, (|hit c (some a)| + r (some a)) := by
      refine sum_le_sum fun a _ => ?_
      simpa only [dev, abs_of_nonneg (hr.1 (some a))] using
        abs_sub (hit c (some a)) (r (some a))
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith

theorem contrast_bound (hr : IsLaw r) {B : ℝ} (hb : 0 ≤ B)
    {x : Fin k → ℝ} (hx : ∀ a, |x a| ≤ B) (c : Colour k) :
    |Covariance.contrast r x c| ≤ 2 * B := by
  rw [Covariance.contrast]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a, B * |dev r c a| := by
      refine sum_le_sum fun a _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hx a) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (dev_sum_abs hr c) hb

/-- The contribution of a single letter to the margin-only system. -/
theorem margin_bound (hh : 1 ≤ h) (hk : 1 ≤ K) (b : Covariance.Bounds A p q r h K)
    (hr : IsLaw r) (hH : 1 ≤ H) (x : Fin k → ℝ)
    (hx : Gaussian.q ((n : ℝ) • marginCov r) x ≤ H ^ 2) (z : Fin n) (c : Colour k) :
    |x ⬝ᵥ marginObs n r z c| ≤ 2 * K * h * H / Real.sqrt n := by
  have hh' := zero_lt_one.trans_le hh
  have hk' := zero_lt_one.trans_le hk
  have hH' := zero_lt_one.trans_le hH
  exact (contrast_bound hr (by positivity : 0 ≤ K * h * H / Real.sqrt n)
    (b.single_coord hH x hx) c).trans_eq (by ring)

end
end BlockLaws.Tilt
