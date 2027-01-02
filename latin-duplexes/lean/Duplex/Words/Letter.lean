module

public import Duplex.Words.Core

@[expose] public section

/-!
# The series of one letter

A letter has an amplitude `a`, a multiplicity `k`, and a formal variable `V = 1 + y` of its block.
-/

namespace Duplex.Words
open Finset Duplex.Pairs
open scoped BigOperators Classical

noncomputable section
variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- The series of `exp (x² / 2)`. -/
def bell (A : Type) [CommRing A] [Algebra ℚ A] : PowerSeries A :=
  PowerSeries.mk fun k => if Even k then halves A (k / 2) else 0

lemma series_ext {F G : PowerSeries A} (h0 : PowerSeries.coeff 0 F = PowerSeries.coeff 0 G)
    (h : PowerSeries.derivative F = PowerSeries.derivative G) : F = G := by
  ext k
  rcases k with _ | k
  · exact h0
  · have e := congrArg (PowerSeries.coeff k) h
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at e
    have u : IsUnit ((k : A) + 1) := by
      have := (isUnit_iff_ne_zero.2 (show ((k : ℚ) + 1) ≠ 0 by positivity)).map (algebraMap ℚ A)
      simpa using this
    exact u.mul_right_cancel e

lemma derivative_gauss : PowerSeries.derivative (gauss A) = -(PowerSeries.X * gauss A) := by
  ext k
  rw [PowerSeries.coeff_derivative, map_neg]
  rcases k with _ | k
  · rw [PowerSeries.coeff_zero_X_mul, coeff_gauss_one]; simp
  · rw [PowerSeries.coeff_succ_X_mul, ← coeff_gauss_succ]; push_cast; ring

lemma coeff_bell_succ (k : ℕ) :
    PowerSeries.coeff (k + 2) (bell A) * ((k : A) + 2) = PowerSeries.coeff k (bell A) := by
  simp only [bell, PowerSeries.coeff_mk, Nat.even_add, even_two, iff_true]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    rw [show (i + i + 2) / 2 = i + 1 by omega, show (i + i) / 2 = i by omega, ← half_succ i]
    push_cast; ring
  · simp

lemma derivative_bell : PowerSeries.derivative (bell A) = PowerSeries.X * bell A := by
  ext k
  rw [PowerSeries.coeff_derivative]
  rcases k with _ | k
  · rw [PowerSeries.coeff_zero_X_mul]; simp [bell]
  · rw [PowerSeries.coeff_succ_X_mul, ← coeff_bell_succ k]; push_cast; ring

lemma gauss_bell : gauss A * bell A = 1 := by
  refine series_ext ?_ ?_
  · rw [PowerSeries.coeff_mul]; simp [coeff_gauss_zero, bell, halves_zero]
  · have o : PowerSeries.derivative (1 : PowerSeries A) = 0 := by
      ext k; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]; simp
    rw [o, Derivation.leibniz, derivative_gauss, derivative_bell, smul_eq_mul, smul_eq_mul]; ring

/-! ### The letter -/

/-- The factor of a letter of multiplicity `k`. -/
def power (a V : A) : ℕ → A
  | 0 => a
  | k + 1 => a ^ k * (a ^ 2 - (k + 1) * V)

/-- The series of the values of the letter when its multiplicity grows. -/
def rowSeries (a V : A) (k : ℕ) : PowerSeries A := PowerSeries.mk fun l => invFac A l * power a V (k + l)

lemma rowSeries_eq (a V : A) (k : ℕ) :
    rowSeries a V k = expo a * (PowerSeries.C (power a V k) - PowerSeries.C (V * a ^ k) * PowerSeries.X) := by
  ext l
  rw [mul_sub, ← mul_assoc, map_sub, PowerSeries.coeff_mul_C, rowSeries, PowerSeries.coeff_mk]
  rcases l with _ | l
  · simp [coeff_expo_zero, invFac_zero]
  · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, expo, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ← invFac_succ l]
    rcases k with _ | k
    · rw [zero_add]; simp only [power]; ring
    · rw [show k + 1 + (l + 1) = k + l + 1 + 1 by ring]; simp only [power]; push_cast; ring

/-- The series after the change of exponent and the removal of the Gaussian factor; `e` is a constant factor. -/
def letter (e a V : A) (k : ℕ) : PowerSeries A :=
  PowerSeries.C e * (bell A * (expo (V * a) * (PowerSeries.C (power a V k) - PowerSeries.C (V * a ^ k) * PowerSeries.X)))

/-- The letter is the series of values, shifted by the exponent `(V - 1) a`. -/
lemma gauss_letter (e a V : A) (k : ℕ) :
    gauss A * letter e a V k = PowerSeries.C e * (expo ((V - 1) * a) * rowSeries a V k) := by
  have h : expo (V * a) = expo ((V - 1) * a) * expo a := by rw [expo_mul]; congr 1; ring
  rw [letter, rowSeries_eq, h]
  calc _ = (gauss A * bell A) * (PowerSeries.C e * (expo ((V - 1) * a) * (expo a *
      (PowerSeries.C (power a V k) - PowerSeries.C (V * a ^ k) * PowerSeries.X)))) := by ring
    _ = _ := by rw [gauss_bell, one_mul]

lemma coeff_bell_zero : PowerSeries.coeff 0 (bell A) = 1 := by simp [bell, halves_zero]

lemma letter_zero (e a V : A) (k : ℕ) : PowerSeries.coeff 0 (letter e a V k) = e * power a V k := by
  rw [letter, PowerSeries.coeff_C_mul]
  simp [PowerSeries.coeff_mul, coeff_bell_zero, coeff_expo_zero]

lemma coeff_one_mul' (F G : PowerSeries A) : PowerSeries.coeff 1 (F * G) =
    PowerSeries.coeff 0 F * PowerSeries.coeff 1 G + PowerSeries.coeff 1 F * PowerSeries.coeff 0 G := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G]
  simp [sum_range_succ]

lemma coeff_two_mul' (F G : PowerSeries A) : PowerSeries.coeff 2 (F * G) =
    PowerSeries.coeff 0 F * PowerSeries.coeff 2 G + PowerSeries.coeff 1 F * PowerSeries.coeff 1 G +
      PowerSeries.coeff 2 F * PowerSeries.coeff 0 G := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl]

lemma coeff_bell_one : PowerSeries.coeff 1 (bell A) = 0 := by simp [bell]

lemma coeff_expo_one (u : A) : PowerSeries.coeff 1 (expo u) = u := by
  have := coeff_expo_succ u 0; simpa only [coeff_expo_zero, Nat.cast_zero, zero_add, mul_one] using this

lemma linear_zero (p q : A) : PowerSeries.coeff 0 (PowerSeries.C p - PowerSeries.C q * PowerSeries.X) = p := by
  rw [map_sub, PowerSeries.coeff_zero_mul_X, sub_zero, PowerSeries.coeff_zero_C]

lemma linear_one (p q : A) : PowerSeries.coeff 1 (PowerSeries.C p - PowerSeries.C q * PowerSeries.X) = -q := by
  rw [map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_C, PowerSeries.coeff_C, if_neg one_ne_zero, zero_sub]

lemma linear_two (p q : A) : PowerSeries.coeff 2 (PowerSeries.C p - PowerSeries.C q * PowerSeries.X) = 0 := by
  rw [map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C, PowerSeries.coeff_C, if_neg two_ne_zero,
    if_neg one_ne_zero, sub_zero]

lemma letter_first (e a V : A) : PowerSeries.coeff 1 (letter e a V 0) = e * (V * (a ^ 2 - 1)) := by
  rw [letter, PowerSeries.coeff_C_mul, coeff_one_mul', coeff_one_mul', coeff_bell_zero, coeff_bell_one, linear_zero,
    linear_one, coeff_expo_zero, coeff_expo_one, power]
  ring

/-- No isolated error in `V - 1` in degree one, and a small one in degree two. -/
lemma letter_second (e a V : A) :
    2 * PowerSeries.coeff 2 (letter e a V 0) = e * (a * (V ^ 2 * (a ^ 2 - 1) + (1 - V ^ 2))) := by
  have b2 : 2 * PowerSeries.coeff 2 (bell A) = 1 := by
    have := coeff_bell_succ (A := A) 0
    rw [coeff_bell_zero] at this
    rw [mul_comm]; simpa only [Nat.cast_zero, zero_add] using this
  have x2 : 2 * PowerSeries.coeff 2 (expo (V * a)) = V * a * (V * a) := by
    have := coeff_expo_succ (V * a) 1
    rw [coeff_expo_one] at this
    rw [← this]; push_cast; ring
  rw [letter, PowerSeries.coeff_C_mul, coeff_two_mul', coeff_two_mul', coeff_one_mul', coeff_bell_zero,
    coeff_bell_one, linear_zero, linear_one, linear_two, coeff_expo_zero, coeff_expo_one, power]
  have z (F G : PowerSeries A) : PowerSeries.coeff 0 (F * G) = PowerSeries.coeff 0 F * PowerSeries.coeff 0 G := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  rw [z, linear_zero, coeff_expo_zero]
  linear_combination e * a * b2 + e * a * x2

end

end Duplex.Words
