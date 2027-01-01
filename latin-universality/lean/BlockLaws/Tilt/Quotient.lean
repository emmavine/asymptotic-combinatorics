module

public import BlockLaws.Tilt.Solution
public import BlockLaws.Gaussian.Lower

/-!
# Determinant and quotient of Gaussian masses

The normalization for the last margin cancels exactly, including its
dimension-dependent Fourier volume.
-/

@[expose] public section

namespace BlockLaws.Tilt
open Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

theorem base_pos (ha : S.PosDef) : 0 < base S := by
  have hd := ha.det_pos
  unfold base Gaussian.normal
  positivity

theorem base_inv_le (ha : S.PosDef) {M : ℝ} (hM : 1 ≤ M)
    (hentry : ∀ i j, |S i j| ≤ M) :
    (base S)⁻¹ ≤ ((2 * Real.pi) * ((Fintype.card ι : ℝ) + 1) * M) ^ Fintype.card ι := by
  have hp := zero_lt_one.trans_le hM
  have hl := Gaussian.normal_lower ha hM hentry
  have ht := inv_le_inv₀ (base_pos ha) (by positivity :
    0 < (((2 * Real.pi) * ((Fintype.card ι : ℝ) + 1) * M) ^ Fintype.card ι)⁻¹)
  simpa only [inv_inv] using ht.mpr hl

variable {n D i j k : ℕ} {B : Matrix (Block D i j k) (Block D i j k) ℝ}
  {r : Colour k → ℝ}

/-- The two blocks contribute independent determinant factors. -/
theorem joint_det (n : ℕ) (B : Matrix (Block D i j k) (Block D i j k) ℝ)
    (r : Colour k → ℝ) :
    (joint n B r).det = ((n : ℝ) ^ Fintype.card (Block D i j k)) ^ 2 *
      B.det * ((n : ℝ) • marginCov r).det := by
  rw [joint, det_fromBlocks_zero₂₁, det_smul, ← pow_mul, Nat.mul_comm, pow_mul]

theorem joint_sqrt_det (n : ℕ) (hb : B.PosDef) (r : Colour k → ℝ) :
    Real.sqrt (joint n B r).det = (n : ℝ) ^ Fintype.card (Block D i j k) *
      Real.sqrt B.det * Real.sqrt ((n : ℝ) • marginCov r).det := by
  have hd := hb.det_pos
  rw [joint_det, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-- Cancellation of the margin leaves the block density at its center. -/
theorem base_ratio (hn : 0 < n) (hb : B.PosDef)
    (hr : ((n : ℝ) • marginCov r).PosDef) :
    base (joint n B r) / base ((n : ℝ) • marginCov r) =
      1 / (((n : ℝ) * Real.sqrt (2 * Real.pi)) ^ Fintype.card (Block D i j k) *
        Real.sqrt B.det) := by
  have hB := hb.det_pos
  have hR := hr.det_pos
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hp : (2 * Real.pi) ^ Fintype.card (Block D i j k) =
      (Real.sqrt (2 * Real.pi) ^ Fintype.card (Block D i j k)) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  unfold base Gaussian.normal
  rw [joint_sqrt_det n hb]
  simp only [Coord, Fintype.card_sum, pow_add, Fintype.card_fin]
  rw [hp, mul_pow (n : ℝ)]
  field_simp

variable {A : Array3 n D} {s : Sizes i} {t : Sizes j} {u : Sizes k}

/-- The normalized joint main term divided by the normalized margin main term
is exactly the reference density at the prescribed grid point. -/
theorem quotient (hn : 0 < n) (hb : (V A s t u).PosDef)
    (hr : ((n : ℝ) • marginCov (prob n u)).PosDef) (l : Mark D)
    (x : Block D i j k → ℤ) :
    Real.exp (-radiusSq A l s t u x / 2) * base (joint n (V A s t u) (prob n u)) /
      base ((n : ℝ) • marginCov (prob n u)) = reference A l s t u x := by
  rw [mul_div_assoc, base_ratio hn hb hr, mul_one_div, reference]

theorem identities (hn : 0 < n) (hb : (V A s t u).PosDef)
    (hr : ((n : ℝ) • marginCov (prob n u)).PosDef) (l : Mark D)
    (x : Block D i j k → ℤ) : Identities A l s t u x :=
  identities_of_parts (solve hn hb l x) (raw_dot hn hb l x)
    (radius_nonneg hn hb l x) (quotient hn hb hr l x)

end
end BlockLaws.Tilt
