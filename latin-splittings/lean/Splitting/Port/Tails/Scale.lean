module

/- Adapted from ProperPlex/Tails/Scale.lean of the library ProperPlex. -/

public import Splitting.Port.Sparse.Main

/-! # Order and uniform exponential bounds for the Fourier tails -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {m n r : ℕ} {α : ℝ}

/-- Action threshold, in units of nr. -/
def cutoff (m : ℕ) : ℝ := 8 * (400 * (m : ℝ) + 1)

theorem cutoff_one (m : ℕ) : 1 ≤ cutoff m := by
  unfold cutoff
  linarith only [Nat.cast_nonneg (α := ℝ) m]

/-- Joint order for the decomposition, reconstruction and tail estimates. -/
def tailOrder (α : ℝ) (m : ℕ) : ℕ :=
  max (classOrder α m (cutoff m))
    (max m (max ⌈classC α m (cutoff m)⌉₊ ⌈(10 : ℝ) ^ 10 / α ^ 2⌉₊))

theorem tailOrder_class : classOrder α m (cutoff m) ≤ tailOrder α m := le_max_left _ _

theorem tailOrder_m (h : tailOrder α m ≤ r) : m ≤ r :=
  le_trans ((le_max_left _ _).trans (le_max_right _ _)) h

theorem tailOrder_C (h : tailOrder α m ≤ r) : classC α m (cutoff m) ≤ r := by
  have hh := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp h).2).2).1
  exact (Nat.le_ceil _).trans (by exact_mod_cast hh)

theorem tailOrder_alpha (ha : 0 < α) (h : tailOrder α m ≤ r) : 10 ^ 10 ≤ α ^ 2 * r := by
  have hh := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp h).2).2).2
  rw [mul_comm, ← div_le_iff₀ (by positivity)]
  exact (Nat.le_ceil _).trans (by exact_mod_cast hh)

/-- A fourth-order exponent, uniform for every structure at the chosen scale. -/
def tailCost (α : ℝ) (r : ℕ) : ℝ := min 1 (α ^ 2 / 131072) * (r : ℝ) ^ 4

theorem tailCost_small (α : ℝ) (r : ℕ) : tailCost α r ≤ (r : ℝ) ^ 4 :=
  mul_le_of_le_one_left (by positivity) (min_le_left _ _)

theorem tailCost_action (α : ℝ) (r : ℕ) : 8 * tailCost α r ≤ α ^ 2 * (r : ℝ) ^ 4 / 16384 := by
  unfold tailCost
  linarith only [mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (α ^ 2 / 131072))
    (by positivity : 0 ≤ (r : ℝ) ^ 4)]

theorem tailCost_large (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) :
    1000 * (r : ℝ) ^ 3 ≤ tailCost α r := by
  have h : 1000 ≤ min 1 (α ^ 2 / 131072) * (r : ℝ) := by
    rw [min_mul_of_nonneg _ _ (by positivity)]
    exact le_min (by simpa using (growth_of_scale hs).large) (by linarith only [tailOrder_alpha ha hr])
  unfold tailCost
  rw [show (r : ℝ) ^ 4 = r * (r : ℝ) ^ 3 by ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem tailCost_nr (hs : Scale n r) (α : ℝ) : 6 * tailCost α r ≤ (n : ℝ) * r := by
  have h : 6 * (r : ℝ) ^ 3 ≤ n :=
    by exact_mod_cast hs.pow_budget (by have := hs.large; omega : 6 ≤ r) (by decide : 3 < 1000)
  linarith only [tailCost_small α r, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r)]

theorem scale_exp (hs : Scale n r) : (n : ℝ) ≤ Real.exp r := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (2 : ℝ) ^ r := by exact_mod_cast (show n ≤ 2 ^ r by have := hs.upper; omega)
    _ ≤ Real.exp 1 ^ r := pow_le_pow_left₀ (by norm_num) h _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

theorem three_exp (hs : Scale n r) : (3 : ℝ) ≤ Real.exp r :=
  le_trans (by linarith only [(growth_of_scale hs).large]) (Real.add_one_le_exp _)

theorem vertices_exp (hs : Scale n r) {V : Type} [Fintype V] (hv : Fintype.card V ≤ 3 * n) :
    (Fintype.card V : ℝ) ≤ Real.exp (2 * r) := by
  rw [two_mul, Real.exp_add]
  exact (show (Fintype.card V : ℝ) ≤ 3 * n by exact_mod_cast hv).trans
    (mul_le_mul (three_exp hs) (scale_exp hs) (by positivity) (by positivity))

theorem modulus_exp (hs : Scale n r) : (modulus n : ℝ) ≤ Real.exp (101 * r) := by
  rw [modulus, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine (mul_le_mul (three_exp hs) (pow_le_pow_left₀ (by positivity) (scale_exp hs) 100)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  norm_num
  ring

end ProperPlex.Fourier

end
