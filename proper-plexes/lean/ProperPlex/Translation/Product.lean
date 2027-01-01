module

public import ProperPlex.Translation.Size

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

variable {ε h : ℝ} {x x' dx y y' dy : ℂ} {α β p q K₁ K₂ : ℝ}

namespace StepSize

variable (s : StepSize J ε h u)
include s

theorem limit : 14 * Fintype.card J * h + ε ≤ 1 := by
  have hh := s.hpos
  have hu := pow_le_one₀ s.nonneg s.scale (n := 6)
  linarith only [s.budget,hu,s.le,hh,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) hh.le]

theorem weighted (hf : Jet ε x dx x' (14 * Fintype.card J * h + ε))
    (hw : Jet ε 1 dy y' (u^3/8)) (hx : ‖x‖ = 1) (hdx : ‖dx‖ ≤ 1) (hdy : ‖dy‖ ≤ 1) :
    Jet ε x (dy*x+dx) (y'*x') (u^3/8+20*(1+Fintype.card J)*h) := by
  have he := s.pos
  have hh := s.hpos
  have hu := s.nonneg
  have hc : u^3/8 ≤ 1 := by linarith only [pow_le_one₀ hu s.scale (n := 3)]
  have he' := hw.mul hf he.le (by positivity) (by positivity)
    (le_of_eq norm_one) hx.le hdy hdx
  rw [one_mul,one_mul] at he'
  apply he'.mono he.le
  have hx' : 1 + u^3/8 ≤ 2 := by linarith
  have hy : 1 + (14 * Fintype.card J * h + ε) ≤ 2 := by linarith only [s.limit]
  have h4 := mul_le_mul (mul_le_mul s.le hx' (by positivity) hh.le) hy (by positivity) (by positivity)
  linarith only [h4,s.le,hh,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) hh.le]

theorem combined {j : ℕ} (hj : j ≤ 3)
    (hx : Jet ε x dx x' (u^3/8+20*(1+Fintype.card J)*h))
    (hy : Jet ε y dy y' (14*h)) (hx' : ‖x‖ = 1) (hy' : ‖y‖ ≤ u^j)
    (hdx : ‖dx‖ ≤ 2) (hdy : ‖dy‖ ≤ 3) :
    Jet ε (x*y) (dx*y+x*dy) (x'*y') (u^(j+3)/2) := by
  have he := s.pos
  have hh := s.hpos
  have hu := s.nonneg
  have hj' := pow_le_one₀ hu s.scale (n := j)
  have h₃ := pow_le_one₀ hu s.scale (n := 3)
  have h₆ := pow_le_one₀ hu s.scale (n := 6)
  have hj₆ := pow_le_pow_of_le_one hu s.scale (show j+3 ≤ 6 by omega)
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) hh.le
  have h₁ : 2 + (u^3/8+20*(1+(Fintype.card J : ℝ))*h) ≤ 3 := by
    linarith only [s.budget,hh,hn,h₃,h₆]
  have h₂ : 3 + 14*h ≤ 4 := by linarith only [s.hsmall]
  have h4 := mul_le_mul (mul_le_mul s.le h₁ (by positivity) hh.le) h₂ (by positivity) (by positivity)
  have ht := mul_le_of_le_one_left
    (by positivity : 0 ≤ 20 * (1+(Fintype.card J : ℝ)) * h) hj'
  apply (hx.mul hy he.le (by positivity) (by positivity) hx'.le hy' hdx hdy).mono he.le
  rw [pow_add]
  rw [pow_add] at hj₆
  linarith only [h4,ht,s.budget,hj₆,hh,hn,mul_nonneg (show 0 ≤ u^j by positivity)
    (show 0 ≤ u^3 by positivity)]

end StepSize

end

end ProperPlex.Stein
