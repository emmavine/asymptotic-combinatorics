module

public import BlockLaws.Covariance.Joint
public import BlockLaws.Covariance.Colour

/-!
# Widths of the ellipsoids in raw coordinates
-/

@[expose] public section

namespace BlockLaws.Covariance
open Matrix
noncomputable section

/-- A common coordinate bound for the two different scales. -/
theorem coordinate_width {α : Type} [Fintype α] {B : α → α → ℝ} {a b J K H : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hj : 0 ≤ J) (hk : 0 ≤ K) (hjk : J ≤ K ^ 2)
    (hc : Coercive B (J * b ^ 2)) (hH : 0 ≤ H) (x : α → ℝ)
    (hx : a ^ 2 * form B x ≤ H ^ 2) (u : α) : |x u| ≤ K * b * H / a := by
  rw [le_div_iff₀ ha, ← sq_le_sq₀ (by positivity) (by positivity)]
  calc
    _ = a ^ 2 * x u ^ 2 := by rw [mul_pow, sq_abs, mul_comm]
    _ ≤ a ^ 2 * (J * b ^ 2 * form B x) :=
      mul_le_mul_of_nonneg_left ((coord_sq_le_energy x u).trans (hc x)) (sq_nonneg _)
    _ = J * b ^ 2 * (a ^ 2 * form B x) := by ring
    _ ≤ J * b ^ 2 * H ^ 2 := mul_le_mul_of_nonneg_left hx (mul_nonneg hj (sq_nonneg _))
    _ ≤ K ^ 2 * b ^ 2 * H ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hjk (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

variable {n D i j k : ℕ} {r : Colour k → ℝ}
  {B : Matrix (Block D i j k) (Block D i j k) ℝ} {T h K H : ℝ}

theorem block_coord (hn : 0 < n) (hh : 1 ≤ h) (hk : 1 ≤ K) (ht : 0 ≤ T)
    (htk : T ≤ K ^ 2) (hb : Coercive B (T * h ^ 6)) (hr : (marginCov r).PosDef)
    (hH : 1 ≤ H) (x : Coord D i j k → ℝ)
    (hx : Gaussian.q (joint n B r) x ≤ H ^ 2) (u : Block D i j k) :
    |x (.inl u)| ≤ K * h ^ 3 * H / n := by
  have hc : Coercive B (T * (h ^ 3) ^ 2) := by
    rw [← pow_mul]
    exact hb
  exact coordinate_width (by positivity : 0 < (n : ℝ))
    (pow_nonneg (zero_le_one.trans hh) 3) ht (zero_le_one.trans hk) htk hc
    (zero_le_one.trans hH) _ ((block_le_joint hr n B x).trans hx) u

theorem single_coord (hn : 0 < n) (hh : 1 ≤ h) (hk : 1 ≤ K)
    (hr : IsLaw r) (hmr : ∀ a, 1 ≤ h * r a)
    (hH : 1 ≤ H) (x : Fin k → ℝ) (hx : Gaussian.q ((n : ℝ) • marginCov r) x ≤ H ^ 2)
    (u : Fin k) : |x u| ≤ K * h * H / Real.sqrt n := by
  have hc : Coercive (cov r) (1 * h ^ 2) := by
    rw [one_mul]
    exact colour_coercive hr hmr
  refine coordinate_width (by positivity : 0 < Real.sqrt n) (zero_le_one.trans hh)
    zero_le_one (zero_le_one.trans hk) (one_le_pow₀ hk) hc (zero_le_one.trans hH) x ?_ u
  rw [Real.sq_sqrt (Nat.cast_nonneg _), ← scaled_margin_q]
  exact hx

theorem margin_coord (hn : 0 < n) (hh : 1 ≤ h) (hk : 1 ≤ K) (hb : B.PosDef)
    (hr : IsLaw r) (hmr : ∀ a, 1 ≤ h * r a)
    (hH : 1 ≤ H) (x : Coord D i j k → ℝ) (hx : Gaussian.q (joint n B r) x ≤ H ^ 2)
    (u : Fin k) : |x (.inr u)| ≤ K * h * H / Real.sqrt n :=
  single_coord hn hh hk hr hmr hH _ ((margin_le_joint hb n r x).trans hx) u

end
end BlockLaws.Covariance
