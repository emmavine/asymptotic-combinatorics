module

/- Adapted from ProperPlex/SteinerArithmetic/Turns.lean of the library ProperPlex. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chord estimates for phases measured in turns -/

@[expose] public section

noncomputable section

namespace Splitting.SteinerShape

open scoped Real ComplexConjugate

/-- The unit complex number corresponding to a phase in turns. -/
def turn (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ))

@[simp] theorem turn_norm (x : ℝ) : ‖turn x‖ = 1 := by
  rw [turn, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem turn_add (x y : ℝ) : turn (x + y) = turn x * turn y := by
  unfold turn
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem turn_int (k : ℤ) : turn k = 1 := by
  unfold turn
  rw [show Complex.I * ((2 * π * k : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem turn_nat (t : ℕ) (x : ℝ) : turn (t * x) = turn x ^ t := by
  unfold turn
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem turn_upper (x : ℝ) : ‖turn x - 1‖ ≤ 8 * |x| := by
  calc
    _ ≤ ‖2 * π * x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * π * |x| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

theorem turn_lower (x : ℝ) (hx : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖turn x - 1‖ := by
  have hp := Real.pi_pos
  have he : |π * x| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hx hp.le).trans_eq (by ring)
  calc
    _ = 2 * (2 / π * |π * x|) := by
      rw [abs_mul, abs_of_pos hp]
      field_simp
      ring
    _ ≤ 2 * |Real.sin (π * x)| :=
      mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin he) (by norm_num)
    _ = ‖turn x - 1‖ := by
      rw [turn, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * π * x / 2 = π * x by ring,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem turn_round (x : ℝ) : 4 * |x - round x| ≤ ‖turn x - 1‖ := by
  have he : turn (x - round x) = turn x := by
    calc
      _ = turn (x - round x) * turn (round x) := by rw [turn_int, mul_one]
      _ = _ := by rw [← turn_add, sub_add_cancel]
  exact (turn_lower _ (abs_sub_round x)).trans_eq (by rw [he])

theorem turn_eighteen (x : ℝ) (hx : ‖turn x ^ 18 - 1‖ ≤ 18 / 1000) :
    ∃ a : ℤ, ∃ ξ : ℝ, x = (a : ℝ) / 18 + ξ ∧ |ξ| ≤ 1 / 1000 := by
  let a := round (18 * x)
  have he := turn_round (18 * x)
  have ht : turn (18 * x) = turn x ^ 18 := by simpa using turn_nat 18 x
  rw [ht] at he
  refine ⟨a, x - (a : ℝ) / 18, by ring, ?_⟩
  have ha : |18 * x - (a : ℝ)| ≤ 18 / 1000 := by unfold a; linarith [abs_nonneg (18 * x - round (18 * x))]
  rw [abs_le] at ha ⊢
  constructor <;> linarith

theorem mul_conj_unit {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  simp [Complex.mul_conj', hz]

/-- A power of a point on the unit circle is controlled by telescoping. -/
theorem power_chord {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖z ^ k - 1‖ ≤ k * ‖z - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = ‖z ^ k * (z - 1) + (z ^ k - 1)‖ := by rw [pow_succ]; congr 1; ring
      _ ≤ ‖z ^ k * (z - 1)‖ + ‖z ^ k - 1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ]; linarith

end Splitting.SteinerShape

end
