module

public import DesignCount.Statement

@[expose] public section

/-!
# The cumulants of a Bernoulli variable, up to order six

Each derivative of the logarithm of the moment generating function is a polynomial in the tilted mean
`σ`, which satisfies `σ' = σ (1 - σ)`.
-/

namespace DesignCount

noncomputable section

variable {p : ℝ}

/-- The mean of the tilted variable. -/
def tiltMean (p u : ℝ) : ℝ := p * Real.exp u / (1 - p + p * Real.exp u)

theorem tiltMean_zero (p : ℝ) : tiltMean p 0 = p := by simp [tiltMean]

theorem tiltMean_pos (h₀ : 0 < p) (h₁ : p < 1) (u : ℝ) : 0 < 1 - p + p * Real.exp u := by
  have := mul_pos h₀ (Real.exp_pos u); linarith

theorem tiltMean_deriv (h₀ : 0 < p) (h₁ : p < 1) (u : ℝ) :
    HasDerivAt (tiltMean p) (tiltMean p u * (1 - tiltMean p u)) u := by
  have hD := (tiltMean_pos h₀ h₁ u).ne'
  have h₂ : HasDerivAt (fun u => p * Real.exp u) (p * Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_mul p
  have h := h₂.div (h₂.const_add (1 - p)) hD
  have h' : HasDerivAt (tiltMean p) _ u := h
  convert h' using 1
  rw [tiltMean]; field_simp

/-- One more derivative. -/
theorem step_deriv (h₀ : 0 < p) (h₁ : p < 1) {g : ℝ → ℝ} {r : ℕ} {P P' : ℝ → ℝ}
    (hP : ∀ s, HasDerivAt P (P' s) s) (h : iteratedDeriv r g = fun u => P (tiltMean p u)) :
    iteratedDeriv (r + 1) g = fun u => (fun s => P' s * (s * (1 - s))) (tiltMean p u) := by
  funext u
  rw [iteratedDeriv_succ, h]
  exact ((hP _).comp u (tiltMean_deriv h₀ h₁ u)).deriv

/-- **The cumulants of order three to six.** -/
theorem kappa_values (h₀ : 0 < p) (h₁ : p < 1) :
    kappa p 3 = p * (1 - p) * (1 - 2 * p) ∧
    kappa p 4 = p * (1 - p) * (1 - 6 * (p * (1 - p))) ∧
    kappa p 5 = p * (1 - p) * (1 - 2 * p) * (1 - 12 * (p * (1 - p))) ∧
    kappa p 6 = p * (1 - p) * (1 - 30 * (p * (1 - p)) + 120 * (p * (1 - p)) ^ 2) := by
  set g : ℝ → ℝ := fun u => Real.log (1 - p + p * Real.exp u) with hg
  have d₁ : iteratedDeriv 1 g = fun u => (fun s => s) (tiltMean p u) := by
    funext u
    rw [iteratedDeriv_one]
    have h₂ : HasDerivAt (fun u => p * Real.exp u) (p * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul p
    exact ((h₂.const_add (1 - p)).log (tiltMean_pos h₀ h₁ u).ne').deriv
  have q : ∀ (a b c d e f s : ℝ), HasDerivAt
      (fun s => a * s + b * s ^ 2 + c * s ^ 3 + d * s ^ 4 + e * s ^ 5 + f * s ^ 6)
      (a + 2 * b * s + 3 * c * s ^ 2 + 4 * d * s ^ 3 + 5 * e * s ^ 4 + 6 * f * s ^ 5) s := by
    intro a b c d e f s
    have h := (((((hasDerivAt_id s).const_mul a).add ((hasDerivAt_pow 2 s).const_mul b)).add
      ((hasDerivAt_pow 3 s).const_mul c)).add ((hasDerivAt_pow 4 s).const_mul d)).add
      ((hasDerivAt_pow 5 s).const_mul e) |>.add ((hasDerivAt_pow 6 s).const_mul f)
    have h' : HasDerivAt
      (fun s => a * s + b * s ^ 2 + c * s ^ 3 + d * s ^ 4 + e * s ^ 5 + f * s ^ 6) _ s := h
    convert h' using 1
    push_cast; ring
  -- a polynomial of degree at most six, given by its coefficients
  have next : ∀ (r : ℕ) (a b c d e : ℝ), iteratedDeriv r g = (fun u =>
      a * tiltMean p u + b * tiltMean p u ^ 2 + c * tiltMean p u ^ 3 + d * tiltMean p u ^ 4 + e * tiltMean p u ^ 5 +
        0 * tiltMean p u ^ 6) → iteratedDeriv (r + 1) g = fun u =>
      a * tiltMean p u + (2 * b - a) * tiltMean p u ^ 2 + (3 * c - 2 * b) * tiltMean p u ^ 3 +
        (4 * d - 3 * c) * tiltMean p u ^ 4 + (5 * e - 4 * d) * tiltMean p u ^ 5 +
        (-5 * e) * tiltMean p u ^ 6 := by
    intro r a b c d e h
    rw [step_deriv h₀ h₁ (q a b c d e 0) h]
    funext u; ring
  have d₂ := next 1 1 0 0 0 0 (by rw [d₁]; funext u; ring)
  have d₃ := next 2 1 (-1) 0 0 0 (by rw [d₂]; funext u; ring)
  have d₄ := next 3 1 (-3) 2 0 0 (by rw [d₃]; funext u; ring)
  have d₅ := next 4 1 (-7) 12 (-6) 0 (by rw [d₄]; funext u; ring)
  have d₆ := next 5 1 (-15) 50 (-60) 24 (by rw [d₅]; funext u; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kappa, ← hg, d₃]; simp only [tiltMean_zero]; ring
  · rw [kappa, ← hg, d₄]; simp only [tiltMean_zero]; ring
  · rw [kappa, ← hg, d₅]; simp only [tiltMean_zero]; ring
  · rw [kappa, ← hg, d₆]; simp only [tiltMean_zero]; ring

end

end DesignCount
