module

public import BlockLaws.Model.Scale
public import BlockLaws.Transform.Statement
public import BlockLaws.Model.Target
public import BlockLaws.Gaussian.Conclusion
public import BlockLaws.Transform.Words

@[expose] public section

namespace BlockLaws.Transform

open Finset

variable {n D i j k : ℕ}

noncomputable section

open Gaussian Model MeasureTheory

variable {ι : Type} [Fintype ι] {r : Colour k → ℝ} {M : Matrix ι ι ℝ}
  {F : Fin n → Colour k → ι → ℝ} {w t y : ι → ℝ}

def volumeFactor (ι : Type) [Fintype ι] : ℝ := (2 * Real.pi) ^ Fintype.card ι

theorem volumeFactor_pos (ι : Type) [Fintype ι] : 0 < volumeFactor ι := by
  unfold volumeFactor
  positivity

theorem wave_continuous (v : ι → ℝ) :
    Continuous (fun t : ι → ℝ => Complex.exp (((t ⬝ᵥ v : ℝ) : ℂ) * Complex.I)) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.dotProduct continuous_const)).mul
      continuous_const)

theorem wave_integral {v : ι → ℝ} {E : Prop} [Decidable E] (h : Detects v E) :
    (∫ t in cube ι, Complex.exp (((t ⬝ᵥ v : ℝ) : ℂ) * Complex.I)) =
      (if E then (volumeFactor ι : ℂ) else 0) := by
  split
  next he => exact (cubeInversion ι).constant (h.1 he)
  next he =>
    obtain ⟨a,ha,hm⟩ := h.2 he
    exact (cubeInversion ι).cancel a ha hm

theorem inverse_kernel {E : Paint n k → Prop} (ht : M.mulVec w = y)
    (h : ∀ Z, Detects (total F Z - y) (E Z)) :
    (∫ t in cube ι, kernel M r F w t) =
       ((volumeFactor ι * Real.exp (q M w / 2) * mass (iid r) E : ℝ) : ℂ) := by
  classical
  subst y
  simp_rw [kernel_sum]
  rw [integral_finsetSum]
  · unfold mass
    rw [mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun Z _ => ?_
    rw [integral_const_mul, wave_integral (h Z)]
    by_cases hz : E Z
    · have hY := sub_eq_zero.mp ((h Z).1 hz)
      rw [if_pos hz,if_pos hz,hY,show w ⬝ᵥ M.mulVec w = q M w from rfl,
        show q M w - q M w / 2 = q M w / 2 by ring]
      push_cast
      ring
    · simp [hz]
  · exact fun Z _ => (continuous_const.mul
      (wave_continuous (total F Z - M.mulVec w))).integrableOn_Icc

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}
  {f : Ω → Fin n → Colour k → ι → ℝ} {E : Ω → Paint n k → Prop}

def mixture (M : Matrix ι ι ℝ) (r : Colour k → ℝ) (p : Ω → ℝ)
    (f : Ω → Fin n → Colour k → ι → ℝ) (w t : ι → ℝ) : ℂ :=
  ∑ a, (p a : ℂ) * kernel M r (f a) w t

theorem mix_continuous (M : Matrix ι ι ℝ) (r : Colour k → ℝ) (p : Ω → ℝ)
    (f : Ω → Fin n → Colour k → ι → ℝ) (w : ι → ℝ) :
    Continuous (mixture M r p f w) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (kernel_continuous ..)

theorem inverse_mixture (ht : M.mulVec w = y)
    (h : ∀ a, p a ≠ 0 → ∀ Z, Detects (total (f a) Z - y) (E a Z)) :
    (∫ t in cube ι, mixture M r p f w t) =
       ((volumeFactor ι * Real.exp (q M w / 2) *
         avg p (fun a => mass (iid r) (E a)) : ℝ) : ℂ) := by
  unfold mixture
  rw [integral_finsetSum]
  · unfold avg
    rw [mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
    by_cases ha : p a = 0
    · simp [ha]
    · rw [inverse_kernel ht (h a ha),mul_left_comm]
      push_cast
      ring
  · exact fun a _ =>
      (continuous_const.mul (kernel_continuous M r (f a) w)).integrableOn_Icc

end
end BlockLaws.Transform
