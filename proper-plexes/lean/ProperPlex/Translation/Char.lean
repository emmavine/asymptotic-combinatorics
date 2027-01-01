module

public import ProperPlex.Translation.Shift
public import ProperPlex.Stein.Positivity

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

variable {ε h : ℝ} {x x' dx y y' dy : ℂ} {α β p q K₁ K₂ : ℝ}

namespace Box

theorem char_error {q d e : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : |d| ≤ 1)
    (hδ : |p - q - ε*d| ≤ ε*e) :
    Jet ε (char q) (char q * (d * I)) (char p) (e + ε) := by
  have hh : ‖((ε * d : ℝ) : ℂ) * I‖ ≤ ε := by
    rw [norm_mul, norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg he]
    exact mul_le_of_le_one_right he hd
  have ht := norm_exp_sub_one_sub_id_le (hh.trans he')
  have hx : ‖char p - char (q + ε*d)‖ ≤ ε*e := by
    apply (char_lip _ _).trans
    rwa [← sub_sub]
  have hw : char p - char q - ε * (char q * (d * I)) =
      (char p - char (q + ε*d)) + char q *
        (char (ε*d) - 1 - ((ε*d : ℝ) : ℂ) * I) := by
    rw [char_add, ofReal_mul]
    ring
  unfold Jet
  rw [hw,mul_add ε e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_char,one_mul,← pow_two]
  exact add_le_add hx (ht.trans (pow_le_pow_left₀ (norm_nonneg _) hh _))

end Box

namespace Shift

variable [DecidableEq Ω] (s : Shift B ε h u a)
include s

theorem char_step (hs : StepSize J ε h u) (hb : Bounds B L u v)
    (hd : 3 * L * u^2 ≤ 1) {ω : Ω} (hω : ω ∈ B.S)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Jet ε (Box.char (t * B.F ω))
      (Box.char (t * B.F ω) * ((t * B.D a ω : ℝ) * I))
      (Box.char (t * B.F (s.τ ω))) (14 * Fintype.card J * h + ε) := by
  apply Box.char_error hs.pos.le hs.epsmall
  · rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans ((hb.deriv _ _ hω).trans hd)
  · rw [← mul_sub,mul_left_comm ε,← mul_sub,abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans (s.cubic_delta hs hb hω)

end Shift

end

end ProperPlex.Stein
