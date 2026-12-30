module

public import SteinerMaxima.Rank.Scope
public import SteinerMaxima.Series.Basic

@[expose] public section

/-! Transfer of a one-step error to the scalar recurrence. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned FreeRows Mean

namespace Rank

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ T c e : ℝ} {H : Site n} {A j : ℕ}

open Series

lemma factor_norm (j : ℕ) (z : ℂ) : ‖z‖ ≤ ‖((j:ℂ)+1) * z‖ := by
  rw [norm_mul, show ‖(j:ℂ)+1‖ = (j:ℝ)+1 by
    simpa using Complex.norm_natCast (j+1)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by simp)

lemma combine (c e : ℝ) (hc : 0 ≤ c) (j : ℕ) (b z y Z v : ℂ)
    {A B C D M : ℝ} (h₁ : ‖((j:ℂ)+1)*z - (b*y-6*v)‖ ≤ A)
    (h₂ : ‖b-(c:ℂ)‖ ≤ B) (h₃ : ‖y‖ ≤ M)
    (h₄ : ‖y-Z*(coef c e j:ℂ)‖ ≤ C)
    (h₅ : ‖v-(e:ℂ)*(Z*(before c e j:ℂ))‖ ≤ D) :
    ‖z-Z*(coef c e (j+1):ℂ)‖ ≤ A + B*M + c*C + 6*D := by
  have he : ((j:ℂ)+1) * (coef c e (j+1):ℂ) =
      (c:ℂ) * (coef c e j:ℂ) - 6 * (e:ℂ) * (before c e j:ℂ) := by
    exact_mod_cast recursion c e j
  have hB := (norm_nonneg _).trans h₂
  refine (factor_norm j _).trans ?_
  rw [show ((j:ℂ)+1) * (z-Z*(coef c e (j+1):ℂ)) =
    (((j:ℂ)+1)*z-(b*y-6*v)) + (b-(c:ℂ))*y + (c:ℂ)*(y-Z*(coef c e j:ℂ)) -
      6 * (v-(e:ℂ)*(Z*(before c e j:ℂ))) by
        rw [mul_sub, mul_left_comm _ Z, he]
        ring]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ ?_)) ?_)) ?_)
  · rw [norm_mul]
    exact mul_le_mul h₂ h₃ (norm_nonneg _) hB
  · rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left h₄ hc
  · rw [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left h₅ (by norm_num)

def nextError (A : ℕ) (T c e : ℝ) (j : ℕ) (X Y : ℝ) (n : ℕ) : ℝ :=
  rest (amount A T) (price (amount A T) T j) T n +
  246*(T/n)*amount A T + c*X + 6 * cubeCost (amount A T) T A (before c e j) Y n

def errors (A : ℕ) (T c e : ℝ) (n : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | j+1 => (nextError A T c e j (errors A T c e n j).1 (errors A T c e n j).2 n,
      (errors A T c e n j).1)

lemma errors_nonneg (ht : 0 ≤ T) (hc : 0 ≤ c) (A n j : ℕ) (e : ℝ) :
    0 ≤ (errors A T c e n j).1 ∧ 0 ≤ (errors A T c e n j).2 := by
  induction j with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ih
    refine ⟨?_, h₁⟩
    have ha := amount_nonneg A ht
    have hp := price_nonneg ha ht j
    simp only [errors, nextError, rest, cubeCost]
    positivity

end Rank

end

end SteinerMaxima
