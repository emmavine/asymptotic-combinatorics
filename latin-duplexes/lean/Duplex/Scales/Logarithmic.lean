module

public import Duplex.Scales.Basic

@[expose] public section

/-!
# The power whose exponent grows with the logarithm

`tiny n` is `n` to the power `-100 * (1 + ⌈log n⌉)`. The file also bounds the length of a list of separated words,
and the number of times a determinant can double.
-/

namespace Duplex.Scales
namespace Large

variable {n : ℕ} {η Q : ℝ} (h : Large η Q n)
include h

theorem log_pos : 0 < Real.log n := by
  by_contra hl
  have h0 : Real.log n = 0 := le_antisymm (not_lt.mp hl) h.log_nonneg
  have h1 := h.two
  rw [Real.rpow_def_of_pos h.n_pos, h0, zero_mul, Real.exp_zero] at h1
  norm_num at h1

theorem log_const_le {C : ℝ} (hC0 : 0 < C) (hC : C ≤ Q) : Real.log C ≤ η * Real.log n := by
  rw [← Real.log_rpow h.n_pos]
  exact Real.log_le_log hC0 (hC.trans h.const)

/-- `2 ^ p ≤ C * n` gives `p < 4 * log n`. -/
theorem length_lt (hη : η ≤ 1) {C : ℝ} (hC0 : 0 < C) (hC : C ≤ Q) {p : ℕ} (hp : (2 : ℝ) ^ p ≤ C * n) :
    (p : ℝ) < 4 * Real.log n := by
  have h1 := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_mul hC0.ne' h.n_pos.ne'] at h1
  have h2 := h.log_const_le hC0 hC
  have h3 := h.log_pos
  have h4 := Real.log_two_gt_d9
  have h5 : η * Real.log n ≤ 1 * Real.log n := by gcongr
  have h6 : (p : ℝ) * (1 / 2) ≤ p * Real.log 2 := by gcongr; linarith
  nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

end Large

/-- The regularising constant of the norm on the space of coefficients. -/
noncomputable def tiny (n : ℕ) : ℝ := n ^ᵣ (-100 * (1 + (⌈Real.log n⌉₊ : ℝ)))

namespace Large

variable {n : ℕ} {η Q : ℝ} (h : Large η Q n)
include h

theorem tiny_pos : 0 < tiny n := h.pos _

/-- For a list of length `p < 4 * log n`, the constant is below `n ^ (-8 p - 5)`. -/
theorem tiny_le_length {p : ℕ} (hp : (p : ℝ) < 4 * Real.log n) : tiny n ≤ n ^ᵣ (-8 * p - 5) :=
  h.mono (by linarith [Nat.le_ceil (Real.log n), h.log_nonneg])

/-- If `2 ^ τ` is at most the ratio of the extreme determinants, then `τ` is at most a cube of the logarithm. -/
theorem rounds_le {p τ : ℕ} (hp : (p : ℝ) < 4 * Real.log n)
    (hτ : (2 : ℝ) ^ τ * n ^ᵣ (-3 * p) ≤ p.factorial * (tiny n)⁻¹ ^ p) :
    (τ : ℝ) ≤ 1700 * (1 + Real.log n) ^ 3 := by
  set x := Real.log n with hx
  have hx0 : 0 < x := h.log_pos
  have h1 := Real.log_le_log (by have := h.pos (-3 * p); positivity) hτ
  have hf : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [Real.log_mul (by positivity) (h.pos _).ne', Real.log_mul hf.ne' (by have := h.tiny_pos; positivity),
    Real.log_pow, Real.log_pow, Real.log_inv, tiny, Real.log_rpow h.n_pos, Real.log_rpow h.n_pos, ← hx] at h1
  have h2 : Real.log p.factorial ≤ p * p := by
    have h3 : (p.factorial : ℝ) ≤ p ^ p := by exact_mod_cast Nat.factorial_le_pow p
    have h4 := Real.log_le_log hf h3
    rw [Real.log_pow] at h4
    exact h4.trans (by gcongr; exact Real.log_le_self (Nat.cast_nonneg p))
  have h5 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h6 : (τ : ℝ) * (1 / 2) ≤ τ * Real.log 2 := by gcongr; linarith [Real.log_two_gt_d9]
  have h7 : (p : ℝ) * (100 * (1 + ⌈x⌉₊) * x) ≤ 4 * x * (100 * (2 + x) * x) := by
    have h8 : (1 : ℝ) + ⌈x⌉₊ ≤ 2 + x := by linarith
    have h0 : (0 : ℝ) ≤ 1 + ⌈x⌉₊ := by positivity
    generalize (1 : ℝ) + ⌈x⌉₊ = y at h8 h0
    gcongr
  have h8 : (p : ℝ) * p ≤ 4 * x * (4 * x) := by gcongr
  have h9 : 3 * (p : ℝ) * x ≤ 3 * (4 * x) * x := by gcongr
  nlinarith [pow_pos hx0 2, pow_pos hx0 3]

end Large

end Duplex.Scales
