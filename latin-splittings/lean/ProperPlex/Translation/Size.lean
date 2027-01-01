module

public import ProperPlex.Translation.Jet

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

variable {ε h : ℝ} {x x' dx y y' dy : ℂ} {α β p q K₁ K₂ : ℝ}

structure StepSize (J : Type) [Fintype J] (ε h u : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ h
  budget : 10000 * (1 + Fintype.card J) * h ≤ u^6
  scale : u ≤ 1
  nonneg : 0 ≤ u

namespace StepSize

variable (s : StepSize J ε h u)
include s

theorem hpos : 0 < h := s.pos.trans_le s.le

theorem hsmall : h ≤ 1/10000 := by
  have hh := s.hpos
  have hu := pow_le_one₀ s.nonneg s.scale (n := 6)
  have he := s.budget
  linarith only [hu,he,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) hh.le]

theorem epsmall : ε ≤ 1 := s.le.trans (s.hsmall.trans (by norm_num))

theorem square {x y d : ℝ} (j : Jet ε x d y h) (hx : |x| ≤ 1) (hd : |d| ≤ 1) :
    Jet ε (x^2 : ℝ) (2*d*x : ℝ) (y^2 : ℝ) (6*h) := by
  have hx' : ‖(x : ℂ)‖ ≤ 1 := by simpa using hx
  have hd' : ‖(d : ℂ)‖ ≤ 1 := by simpa using hd
  have he := j.mul j s.pos.le s.hpos.le s.hpos.le hx' hx' hd' hd'
  push_cast
  rw [show (2 : ℂ) * d * x = d * (x : ℂ) + x * (d : ℂ) by ring, pow_two,pow_two]
  apply he.mono s.pos.le
  have ht := s.hpos
  have h2 : 1 + h ≤ 2 := by linarith only [s.hsmall]
  have h3 := mul_le_mul (mul_le_mul s.le h2 (by positivity) ht.le) h2 (by positivity) (by positivity)
  linarith only [h3]

theorem mixed {x y d b z f : ℝ}
    (j : Jet ε x d y h) (k : Jet ε b f z h) (hx : |x| ≤ 1) (hd : |d| ≤ 1)
    (hb : |b| ≤ 1) (hf : |f| ≤ 1) :
    Jet ε (x*b^2 : ℝ) (d*b^2 + 2*f*(x*b) : ℝ) (y*z^2 : ℝ) (14*h) := by
  have hh := s.hpos
  have h₁ : ‖(x : ℂ)‖ ≤ 1 := by simpa using hx
  have h₂ : ‖(d : ℂ)‖ ≤ 1 := by simpa using hd
  have h₃ : ‖((b^2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hb
  have h₄ : ‖((2*f*b : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 2))
      hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he := j.mul (s.square k hb hf) s.pos.le hh.le (by positivity) h₁ h₃ h₂ h₄
  rw [show ((d*b^2 + 2*f*(x*b) : ℝ) : ℂ) =
    (d : ℂ) * ((b^2 : ℝ) : ℂ) + x * ((2*f*b : ℝ) : ℂ) by push_cast; ring,
    ofReal_mul x, ofReal_mul y]
  apply he.mono s.pos.le
  have h2 : 1 + h ≤ 2 := by linarith only [s.hsmall]
  have h3 : 2 + 6*h ≤ 3 := by linarith only [s.hsmall]
  have h4 := mul_le_mul (mul_le_mul s.le h2 (by positivity) hh.le) h3 (by positivity) (by positivity)
  linarith only [h4,hh]

theorem cube {x y d : ℝ} (j : Jet ε x d y h) (hx : |x| ≤ 1) (hd : |d| ≤ 1) :
    Jet ε (x^3 : ℝ) (3*d*x^2 : ℝ) (y^3 : ℝ) (14*h) := by
  rw [pow_succ',pow_succ' y,show 3*d*x^2 = d*x^2 + 2*d*(x*x) by ring]
  exact s.mixed j j hx hd hx hd

end StepSize

end

end ProperPlex.Stein
