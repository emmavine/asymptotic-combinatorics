module

public import BlockLaws.Model.Scale
public import BlockLaws.Transform.Statement
public import BlockLaws.Model.Target
public import BlockLaws.Gaussian.Conclusion
public import BlockLaws.Transform.Inversion

@[expose] public section

namespace BlockLaws.Transform

open Finset

variable {n D i j k : ℕ}

noncomputable section

open Gaussian Model MeasureTheory

variable {ι : Type} [Fintype ι] {r : Colour k → ℝ} {M : Matrix ι ι ℝ}
  {F : Fin n → Colour k → ι → ℝ} {w t y : ι → ℝ}

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}
  {f : Ω → Fin n → Colour k → ι → ℝ} {E : Ω → Paint n k → Prop}

variable {η H b B : ℝ}

theorem mix_le (hp : ∀ a, 0 ≤ p a) :
    ‖mixture M r p f w t‖ ≤ avg p (fun a => ‖kernel M r (f a) w t‖) := by
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp a)]

theorem mix_near (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a ≤ 1) (hl : 1 - ∑ a, p a ≤ b)
    {g : ℝ} (hg : 0 ≤ g) (hη : 0 ≤ η)
    (h : ∀ a, p a ≠ 0 → ‖kernel M r (f a) w t - (g : ℂ)‖ ≤ η * g) :
    ‖mixture M r p f w t - (g : ℂ)‖ ≤ (η + b) * g := by
  have he : mixture M r p f w t - (g : ℂ) =
      (∑ a, (p a : ℂ) * (kernel M r (f a) w t - g)) -
        ((1 - ∑ a, p a : ℝ) : ℂ) * g := by
    simp only [mixture, mul_sub, sum_sub_distrib,← sum_mul,Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_sum]
    ring
  rw [he,add_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ∑ a, p a * (η * g) := by
        refine norm_sum_le_of_le _ fun a _ => ?_
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp a)]
        by_cases ha : p a = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left (h a ha) (hp a)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (mul_nonneg hη hg) hm
  · rw [norm_mul, Complex.norm_real, Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hg,abs_of_nonneg (sub_nonneg.mpr hm)]
    exact mul_le_mul_of_nonneg_right hl hg

theorem at_zero_le (hη : η ≤ 1)
    (h : ‖kernel M r F w 0 - (Real.exp (-q M 0 / 2) : ℂ)‖ ≤
       η * Real.exp (-q M 0 / 2)) : ‖kernel M r F w 0‖ ≤ 2 := by
  have h' : ‖kernel M r F w 0 - 1‖ ≤ η := by
    simpa [Gaussian.q] using h
  have he := norm_sub_norm_le (kernel M r F w 0) 1
  rw [norm_one] at he
  linarith

theorem at_boundary (hr : IsLaw r) (hQ : q M w = b) (hy : b ≤ w ⬝ᵥ y)
    {S : Paint n k → Prop} (ht : ∀ Z, S Z → total F Z = y)
    (hf : ‖kernel M r F w 0‖ ≤ 2) :
    mass (iid r) S ≤ 2 * Real.exp (-b / 2) := by
  classical
  rw [kernel_zero hr,hQ] at hf
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
  unfold avg mass
  rw [sum_mul]
  refine sum_le_sum fun Z _ => ?_
  have h0 := hr.samples.1 Z
  rw [mul_assoc, ← Real.exp_add]
  split
  next hz =>
    rw [ht Z hz]
    exact le_mul_of_one_le_right h0 (Real.one_le_exp_iff.mpr (by linarith))
  · exact mul_nonneg h0 (Real.exp_pos _).le

theorem mixture_boundary (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a ≤ 1)
    (hr : IsLaw r) (hQ : q M w = b) (hy : b ≤ w ⬝ᵥ y)
    (ht : ∀ a, p a ≠ 0 → ∀ Z, E a Z → total (f a) Z = y)
    (hf : ∀ a, p a ≠ 0 → ‖kernel M r (f a) w 0‖ ≤ 2) :
    avg p (fun a => mass (iid r) (E a)) ≤ 2 * Real.exp (-b / 2) := by
  calc
    _ ≤ ∑ a, p a * (2 * Real.exp (-b / 2)) := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : p a = 0
      · simp [ha]
      exact mul_le_mul_of_nonneg_left (at_boundary hr hQ hy (ht a ha) (hf a ha)) (hp a)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) hm

end
end BlockLaws.Transform
