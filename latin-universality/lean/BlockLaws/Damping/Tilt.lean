module

public import BlockLaws.Damping.Statement
public import BlockLaws.High.Characteristic

@[expose] public section

/-!
# Real exponential tilting

The small real tilt preserves at least half the mass of each atom.
A tilted factor splits into its value at zero frequency and the
characteristic function of the tilted law.
-/

namespace BlockLaws.Damping

open Finset Exposure Real

noncomputable section

variable {α : Type} [Fintype α] {p u : α → ℝ}

def normal (p u : α → ℝ) : ℝ := avg p (fun c => exp (u c))

def tilted (p u : α → ℝ) (c : α) : ℝ := p c * exp (u c) / normal p u

theorem exp_band {x : ℝ} (hx : |x| ≤ 1 / 8) : 7 / 8 ≤ exp x ∧ exp x ≤ 8 / 7 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  refine ⟨by linarith [add_one_le_exp x], ?_⟩
  have he : 7 / 8 ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have h := mul_le_mul_of_nonneg_right he (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  linarith

theorem normal_band (hp : IsLaw p) (hu : ∀ a, |u a| ≤ 1/8) :
    7/8 ≤ normal p u ∧ normal p u ≤ 8/7 := by
  constructor
  · exact (avg_const hp (7/8)).symm.le.trans (avg_mono hp fun a => (exp_band (hu a)).1)
  · exact avg_le hp fun a => (exp_band (hu a)).2

theorem normal_pos (hp : IsLaw p) (hu : ∀ a, |u a| ≤ 1/8) : 0 < normal p u :=
  (show (0:ℝ) < 7/8 by norm_num).trans_le (normal_band hp hu).1

theorem tilted_law (hp : IsLaw p) (hu : ∀ a, |u a| ≤ 1/8) : IsLaw (tilted p u) := by
  have hn := normal_pos hp hu
  refine ⟨fun c => div_nonneg (mul_nonneg (hp.1 c) (exp_pos _).le) hn.le, ?_⟩
  simp only [tilted,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ hn.ne'

theorem tilted_lower (hp : IsLaw p) (hu : ∀ a, |u a| ≤ 1/8) (c : α) :
    p c / 2 ≤ tilted p u c := by
  rw [tilted,le_div_iff₀ (normal_pos hp hu)]
  have he : normal p u / 2 ≤ exp (u c) := by
    linarith [(normal_band hp hu).2, (exp_band (hu c)).1]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (hp.1 c))

theorem factor_zero (p u : α → ℝ) : factor p u 0 = (normal p u : ℂ) := by
  simp [factor,normal,avg,Complex.ofReal_exp]

theorem factor_split (hp : IsLaw p) (hu : ∀ a, |u a| ≤ 1/8) (f : α → ℝ) :
    factor p u f = factor p u 0 * High.wave (tilted p u) f := by
  rw [factor_zero,High.wave,mul_sum]
  apply sum_congr rfl
  intro c _
  have he : normal p u * tilted p u c = p c * exp (u c) := by
    rw [tilted,mul_div_cancel₀ _ (normal_pos hp hu).ne']
  rw [← mul_assoc,← Complex.ofReal_mul,he,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.exp_add,mul_assoc]

/-- It is enough to bound the loss of the squared modulus. -/
theorem factor_damping (hp : IsLaw p) (hu : ∀ a, |u a| ≤ 1/8) {f : α → ℝ} {s : ℝ}
    (hs : 2*s ≤ 1 - ‖High.wave (tilted p u) f‖^2) :
    ‖factor p u f‖ ≤ ‖factor p u 0‖ * exp (-s) := by
  rw [factor_split hp hu f, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq (exp _),← exp_add]
  linarith [add_one_le_exp (-s + -s)]

end
end BlockLaws.Damping
