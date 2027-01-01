module

public import BlockLaws.Tilt.Coordinates
public import BlockLaws.Tilt.Mass

/-!
# Scalar bounds for the tilted observations

The entrywise ellipsoid bounds combine with the total absolute weight of
a slice. The resulting estimate has no further dimension factor.
-/

@[expose] public section

namespace BlockLaws.Tilt
open Finset Matrix
noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {p : Colour i → ℝ}
  {q : Colour j → ℝ} {r : Colour k → ℝ} {h K H C : ℝ} {X : Paint n i} {Y : Paint n j}

private theorem combine (hn : 0 < n) (hh : 1 ≤ h) (hk : 1 ≤ K) (hH : 1 ≤ H) (hC : 1 ≤ C) :
    2 * (K * h ^ 3 * H / n) * (C * Real.sqrt n * H) + 2 * (K * h * H / Real.sqrt n) ≤
      4 * K * C * h ^ 3 * H ^ 2 / Real.sqrt n := by
  have hh' := zero_lt_one.trans_le hh
  have hk' := zero_lt_one.trans_le hk
  have hH' := zero_lt_one.trans_le hH
  have hC' := zero_lt_one.trans_le hC
  have hr : 0 < Real.sqrt n := by positivity
  have he : 2 * (K * h ^ 3 * H / n) * (C * Real.sqrt n * H) =
      2 * K * C * h ^ 3 * H ^ 2 / Real.sqrt n := by
    apply (eq_div_iff hr.ne').mpr
    calc
      _ = (2 * K * C * h ^ 3 * H ^ 2 / n) * (Real.sqrt n) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp
  have hc : 1 ≤ C * h ^ 2 * H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hh)) hH
  have hu := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * K * h * H / Real.sqrt n) hc
  have hw : 2 * (K * h * H / Real.sqrt n) = 2 * K * h * H / Real.sqrt n := by ring
  rw [he, hw]
  exact (add_le_add_right hu _).trans_eq (by ring)

/-- Single-letter control throughout the central ellipsoid. This estimate
is used for both real and imaginary parts of the complex expansion. -/
theorem observation_bound (hn : 0 < n) (hh : 1 ≤ h) (hk : 1 ≤ K)
    (b : Covariance.Bounds A p q r h K) (hr : IsLaw r)
    (hH : 1 ≤ H) (hC : 1 ≤ C) (hg : Good A p q H C X Y)
    (x : Coord D i j k → ℝ) (hx : Gaussian.q (joint n (covariance A p q r) r) x ≤ H ^ 2)
    (z : Fin n) (c : Colour k) :
    |x ⬝ᵥ observation (slice A p q X Y) r z c| ≤ 4 * K * C * h ^ 3 * H ^ 2 / Real.sqrt n := by
  let B := K * h ^ 3 * H / n
  let W := K * h * H / Real.sqrt n
  let y (a : Block D i j k) := x (.inl a)
  let w (a : Fin k) := x (.inr a)
  let U := slice A p q X Y
  have hh' := zero_lt_one.trans_le hh
  have hk' := zero_lt_one.trans_le hk
  have hH' := zero_lt_one.trans_le hH
  have hb : 0 ≤ B := by unfold B; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  have hu (e : Pair D i j) : |Covariance.project r y c e| ≤ 2 * B :=
    contrast_bound hr hb (x := fun a => y (e, a)) (fun a => b.block_coord hH x hx (e, a)) c
  have hv : |Covariance.contrast r w c| ≤ 2 * W :=
    contrast_bound hr hw (b.margin_coord hH x hx) c
  have hs : |∑ e, Covariance.project r y c e * U z e| ≤ 2 * B * (C * Real.sqrt n * H) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ e, 2 * B * |U z e| := by
        refine sum_le_sum fun e _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hu e) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hg.1 z) (by positivity)
  rw [Covariance.observation_dot]
  exact (abs_add_le _ _).trans ((add_le_add hs hv).trans (combine hn hh hk hH hC))

end
end BlockLaws.Tilt
