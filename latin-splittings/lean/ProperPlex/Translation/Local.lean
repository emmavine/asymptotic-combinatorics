module

public import ProperPlex.Translation.Char
public import ProperPlex.Translation.Product
public import ProperPlex.Translation.Boundary

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

variable {ε h : ℝ} {x x' dx y y' dy : ℂ} {α β p q K₁ K₂ : ℝ}

namespace Shift

variable (s : Shift B ε h u a)

/-- Value, derivative and one-step estimate for a monomial of degree at most three. -/
structure Test (s : Shift B ε h u a) (g g' : Ω → ℝ) (j : ℕ) : Prop where
  degree : j ≤ 3
  value : ∀ ω ∈ B.S, |g ω| ≤ u^j
  next : ∀ ω ∈ B.S, |g (s.τ ω)| ≤ 1
  deriv : ∀ ω ∈ B.S, |g' ω| ≤ 3
  step : ∀ ω ∈ B.S, Jet ε (g ω) (g' ω) (g (s.τ ω)) (14*h)

def variation (B : Box Ω J) (a : J) (t : ℝ) (g g' : Ω → ℝ) (ω : Ω) : ℂ :=
  (-(B.X a ω : ℂ) * Box.char (t * B.F ω) +
    Box.char (t * B.F ω) * ((t * B.D a ω : ℝ) * I)) * g ω +
    Box.char (t * B.F ω) * g' ω

def value (B : Box Ω J) (t : ℝ) (g : Ω → ℝ) (ω : Ω) : ℂ :=
  (B.μ ω : ℂ) * (Box.char (t * B.F ω) * g ω)

variable [DecidableEq Ω] {g g' : Ω → ℝ} {j : ℕ}

theorem pointwise (hs : StepSize J ε h u) (hb : Bounds B L u v)
    (hd : 3 * L * u^2 ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hU : s.Test g g' j) {ω : Ω} (hω : ω ∈ B.S) :
    ‖value B t g (s.τ ω) - value B t g ω - ε * (B.μ ω * variation B a t g g' ω)‖ ≤
      B.μ ω * (ε * (u^(j+3)/2)) := by
  obtain ⟨d,hμ,hj⟩ := s.ratio ω hω
  have htD : |t * B.D a ω| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans ((hb.deriv _ _ hω).trans hd)
  have he := s.char_step hs hb hd hω ht ht'
  have h₁ : ‖Box.char (t * B.F ω) * ((t * B.D a ω : ℝ) * I)‖ ≤ 1 := by
    rw [norm_mul,Box.norm_char,one_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact htD
  have h₂ : ‖-(B.X a ω : ℂ)‖ ≤ 1 := by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact (hb.xs _ _ hω).trans hb.scale
  have h₃ := hs.weighted he hj (Box.norm_char _) h₁ h₂
  have h₄ : ‖-(B.X a ω : ℂ) * Box.char (t * B.F ω) +
      Box.char (t * B.F ω) * ((t * B.D a ω : ℝ) * I)‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Box.norm_char,mul_one]
    linarith only [h₁,h₂]
  have hz : ‖(g ω : ℂ)‖ ≤ u^j := by simpa using hU.value _ hω
  have hz' : ‖(g' ω : ℂ)‖ ≤ 3 := by simpa using hU.deriv _ hω
  have hh := hs.combined hU.degree h₃ (hU.step _ hω) (Box.norm_char _) hz h₄ hz'
  unfold Jet at hh
  simp only [value,hμ,ofReal_mul,variation]
  simp only [ofReal_mul] at hh
  rw [mul_assoc (B.μ ω : ℂ),← mul_sub,mul_left_comm (ε : ℂ),← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (B.pos ω hω)]
  simp only [mul_assoc] at hh ⊢
  exact mul_le_mul_of_nonneg_left hh (B.pos ω hω)

end Shift

end

end ProperPlex.Stein
