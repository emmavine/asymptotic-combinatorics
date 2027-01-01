module

public import BlockLaws.Exposure.Average
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace BlockLaws.Exposure
open Finset Real

noncomputable section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {p : β → ℝ}

/-- The entire family of real exponential estimates with a common proxy. -/
def SubG (p f : β → ℝ) (V : ℝ) : Prop :=
  ∀ s : ℝ, avg p (fun x => exp (s * f x)) ≤ exp (s^2 * V / 2)

theorem subG_mono {f : β → ℝ} {V W : ℝ} (h : SubG p f V) (hle : V ≤ W) :
    SubG p f W := by
  intro s
  exact (h s).trans (exp_le_exp.mpr (by gcongr))

theorem chord (s d x : ℝ) (hx : |x| ≤ d) :
    exp (s * x) ≤ cosh (s*d) + x * (sinh (s*d) / d) := by
  by_cases hd : d = 0
  · have he : x = 0 := abs_eq_zero.mp (le_antisymm (hd ▸ hx) (abs_nonneg _))
    simp [hd,he]
  have hd' := lt_of_le_of_ne ((abs_nonneg x).trans hx) (Ne.symm hd)
  have he : |x/d| ≤ 1 := by rw [abs_div,abs_of_pos hd',div_le_iff₀ hd',one_mul]; exact hx
  have hb := Real.exp_mul_le_cosh_add_mul_sinh he (s*d)
  rw [show x/d * (s*d) = s*x by field_simp,show x/d * sinh (s*d) =
    x * (sinh (s*d) / d) by ring] at hb
  exact hb

theorem subG_centered (hp : IsLaw p) {f : β → ℝ} {d : ℝ} (hz : avg p f = 0)
    (hd : ∀ x, |f x| ≤ d) : SubG p f (d^2) := by
  intro s
  refine (avg_mono hp fun x => chord s d (f x) (hd x)).trans ?_
  rw [avg_add,avg_const hp,avg_mul,hz,zero_mul,add_zero,← mul_pow]
  exact cosh_le_exp_half_sq _

theorem subG_step (hp : IsLaw p) (a : α) {f g : (α → β) → ℝ} {V d : ℝ}
    (hf : SubG (iid p) f V)
    (hs : ∀ X b, f (Function.update X a b) = f X)
    (hz : ∀ X, avg p (fun b => g (Function.update X a b)) = 0)
    (hd : ∀ X, |g X| ≤ d) :
    SubG (iid p) (fun X => f X + g X) (V + d^2) := by
  intro s
  rw [← resample hp a]
  calc
    _ ≤ avg (iid p) (fun X => exp (s*f X) * exp (s^2 * d^2 / 2)) := by
      apply avg_mono (iid_law α hp)
      intro X
      simp only [hs,mul_add,exp_add]
      rw [mul_avg]
      exact mul_le_mul_of_nonneg_left (subG_centered hp (hz X)
        (fun b => hd (Function.update X a b)) s) (exp_pos _).le
    _ ≤ exp (s^2*V / 2) * exp (s^2 * d^2 / 2) := by
      rw [avg_mul]
      exact mul_le_mul_of_nonneg_right (hf s) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem subG_tail (hp : IsLaw p) {f : β → ℝ} {V t : ℝ} (h : SubG p f V)
    (hV : 0 < V) (ht : 0 < t) :
    mass p (fun x => t ≤ |f x|) ≤ 2 * exp (-(t^2 / (2*V))) := by
  classical
  let s := t / V
  have hs : 0 < s := div_pos ht hV
  apply le_of_mul_le_mul_right _ (exp_pos (s*t))
  calc
    _ ≤ avg p (fun x => exp (s * f x)) + avg p (fun x => exp (-s * f x)) := by
      unfold mass avg
      dsimp only
      rw [sum_mul,← sum_add_distrib]
      apply sum_le_sum
      intro x _
      split
      · next hx =>
        rw [abs_eq_max_neg, le_max_iff] at hx
        rcases hx with hx | hx
        · exact le_add_of_le_of_nonneg
            (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by gcongr)) (hp.1 _))
            (mul_nonneg (hp.1 _) (exp_pos _).le)
        · apply le_add_of_nonneg_of_le (mul_nonneg (hp.1 _) (exp_pos _).le)
          apply mul_le_mul_of_nonneg_left _ (hp.1 _)
          rw [exp_le_exp,neg_mul,← mul_neg]
          exact mul_le_mul_of_nonneg_left hx hs.le
      · rw [zero_mul]
        exact add_nonneg (mul_nonneg (hp.1 _) (exp_pos _).le)
          (mul_nonneg (hp.1 _) (exp_pos _).le)
    _ ≤ exp (s^2*V / 2) + exp ((-s)^2*V / 2) := add_le_add (h s) (h (-s))
    _ = _ := by
      rw [neg_sq, ← two_mul, mul_assoc, ← exp_add]
      congr 2
      unfold s
      field_simp
      ring

end
end BlockLaws.Exposure
