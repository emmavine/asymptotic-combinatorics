module

public import BlockLaws.Covariance.Forms
public import Mathlib.Data.Fintype.BigOperators

/-!
# One colour factor

The omitted colour contributes its probability to the lower bound. Keeping
this term gives the factor h squared without a dimension-dependent constant.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset
noncomputable section

variable {i : ℕ} {p : Colour i → ℝ} {h : ℝ}

/-- Projection on the deviation vector of a given colour. -/
def contrast (p : Colour i → ℝ) (x : Fin i → ℝ) (c : Colour i) : ℝ :=
  ∑ a, x a * dev p c a

theorem cov_symm (p : Colour i → ℝ) (a b : Fin i) : cov p a b = cov p b a := by
  by_cases he : a = b
  · rw [he]
  · simp [cov, he, Ne.symm he, mul_comm]

theorem cov_abs (hp : IsLaw p) (a b : Fin i) : |cov p a b| ≤ 1 := by
  have hu := mul_le_one₀ (hp.le_one (some a)) (hp.1 (some b)) (hp.le_one (some b))
  have hl := mul_nonneg (hp.1 (some a)) (hp.1 (some b))
  unfold cov
  split <;> rw [abs_le] <;> constructor <;> linarith [hp.1 (some a), hp.le_one (some a)]

theorem colour_card (hp : IsLaw p) (hm : ∀ a, 1 ≤ h * p a) : (i : ℝ) ≤ h := by
  have hu := sum_le_sum (s := univ) (fun a _ => hm a)
  rw [← Finset.mul_sum, hp.2, mul_one] at hu
  have hc : (i : ℝ) + 1 ≤ h := by simpa [Colour, Fintype.card_option] using hu
  linarith

/-- The categorical covariance is the mean of the deviation outer products. -/
theorem cov_eq_avg (hp : IsLaw p) (a b : Fin i) :
    cov p a b = avg p (fun c => dev p c a * dev p c b) := by
  have hh (u : Fin i) : (∑ c, p c * hit c (some u)) = p (some u) := by
    simp [hit, mul_ite]
  have hh' : (∑ c, p c * (hit c (some a) * hit c (some b))) =
      if a = b then p (some a) else 0 := by
    by_cases he : a = b
    · subst b
      simp [hit, mul_ite, ite_mul]
    · simp [hit, he, Ne.symm he, mul_ite, ite_mul]
  symm
  calc
    _ = (∑ c, p c * (hit c (some a) * hit c (some b))) -
        (∑ c, p c * hit c (some a)) * p (some b) -
        (∑ c, p c * hit c (some b)) * p (some a) +
        (∑ c, p c) * (p (some a) * p (some b)) := by
      simp only [avg, dev, Finset.sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      ring
    _ = _ := by
      rw [hh', hh, hh, hp.2, cov]
      ring

theorem colour_moment (hp : IsLaw p) (x : Fin i → ℝ) :
    form (cov p) x = avg p (fun c => contrast p x c ^ 2) := by
  have he : cov p = fun a b => avg p (fun c => dev p c a * dev p c b) :=
    funext fun a => funext (cov_eq_avg hp a)
  rw [he, form_avg p (fun c a b => dev p c a * dev p c b)]
  simp only [form_rank_one, contrast]

theorem colour_variance (p : Colour i → ℝ) (x : Fin i → ℝ) :
    form (cov p) x =
      (∑ a, p (some a) * x a ^ 2) - (∑ a, p (some a) * x a) ^ 2 := by
  calc
    _ = (∑ a, ∑ b : Fin i, if a = b then p (some a) * x a ^ 2 else 0) -
        ∑ a, ∑ b, (p (some a) * x a) * (p (some b) * x b) := by
      simp only [form, cov, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      split
      · subst b
        ring
      · ring
    _ = _ := by
      simp [sq, Finset.sum_mul, Finset.mul_sum]
      exact sum_comm

/-- The square of the lower probability bound controls the variance from below. -/
theorem colour_coercive (hp : IsLaw p) (hm : ∀ a, 1 ≤ h * p a) :
    Coercive (cov p) (h ^ 2) := by
  intro x
  have hsum : (∑ a, p (some a)) = 1 - p none := by
    have hu := hp.2
    rw [Fintype.sum_option] at hu
    linarith
  have hab (a : Fin i) : |p (some a)| = p (some a) := abs_of_nonneg (hp.1 _)
  have hc := signed_sum_sq (fun a => p (some a)) x
  simp only [hab, hsum] at hc
  have hv : p none * (∑ a, p (some a) * x a ^ 2) ≤ form (cov p) x := by
    rw [colour_variance]
    linarith
  calc
    energy x ≤ ∑ a, h ^ 2 * (p none * (p (some a) * x a ^ 2)) := by
      refine sum_le_sum fun a _ => ?_
      have hu := one_le_mul_of_one_le_of_one_le (hm none) (hm (some a))
      exact (le_mul_of_one_le_left (sq_nonneg (x a)) hu).trans_eq (by ring)
    _ = h ^ 2 * (p none * (∑ a, p (some a) * x a ^ 2)) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (sq_nonneg h)

end
end BlockLaws.Covariance
