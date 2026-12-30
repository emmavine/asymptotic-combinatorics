module

public import PerfectCovers.Labels.Statement
public import PerfectCovers.Rigidity.Moments
public import PerfectCovers.LocalLaw.Factorization

@[expose] public section

/-! The weighted mean over characters of a multiplicative defect. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Labelling

variable {n : ℕ} {L : Square n} {A : Finset (Point n)} {M K d ε : ℝ}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

def coefficient (f : H → ℂ) (χ : AddChar H ℂ) := ∑ x, f x * conj (χ x)

theorem inversion (f : H → ℂ) (h : H) :
    ∑ χ : AddChar H ℂ, coefficient f χ * χ h = f h * Fintype.card H := by
  simp only [coefficient,sum_mul,mul_assoc]
  rw [sum_comm]
  have he (x : H) : ∑ χ : AddChar H ℂ, conj (χ x) * χ h =
      if h = x then (Fintype.card H:ℂ) else 0 := by
    simpa only [mul_comm (conj _) _] using char_orthogonal h x
  simp [← mul_sum,he]

theorem parseval (f : H → ℂ) :
    ∑ χ, ‖coefficient f χ‖^2 = (Fintype.card H:ℝ) * ∑ h, ‖f h‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',
    Complex.ofReal_natCast]
  have hf (χ : AddChar H ℂ) : coefficient f χ * conj (coefficient f χ) =
      ∑ h, conj (f h) * (coefficient f χ * χ h) := by
    conv_lhs => rhs; rw [coefficient,map_sum]
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [map_mul,starRingEnd_self_apply]
    ring
  simp only [hf]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_sum,inversion]
  ring

theorem shift_coeff (f : H → ℂ) (g : H) (χ : AddChar H ℂ) :
    coefficient (fun h => f g * f h - f (g+h)) χ = (f g - χ g) * coefficient f χ := by
  have he : χ g * coefficient f χ = ∑ h, f (g+h)*conj (χ h) := by
    rw [coefficient, ← Equiv.sum_comp (Equiv.addLeft g) (fun h => f h*conj (χ h)),mul_sum]
    refine sum_congr rfl fun h _ => ?_
    change χ g * (f (g+h)*conj (χ (g+h))) = _
    rw [χ.map_add_eq_mul,map_mul]
    have hu := Local.mul_conj_eq (χ.norm_apply g)
    calc
      _ = (χ g * conj (χ g)) * (f (g+h)*conj (χ h)) := by ring
      _ = _ := by rw [hu,one_mul]
  rw [sub_mul,he]
  simp only [coefficient,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]

theorem closest (f : H → ℂ) (hf : ∀ h, ‖f h‖ = 1) :
    ∃ χ : AddChar H ℂ, (Fintype.card H:ℝ) * (∑ g, ‖f g-χ g‖^2) ≤
      ∑ g, ∑ h, ‖f g * f h - f (g+h)‖^2 := by
  let T (χ : AddChar H ℂ) := ∑ g, ‖f g - χ g‖^2
  obtain ⟨ψ,_,hψ⟩ := exists_min_image univ T univ_nonempty
  refine ⟨ψ,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card H:ℝ))
  have he : ∑ χ, ‖coefficient f χ‖^2 = (Fintype.card H:ℝ)^2 := by
    rw [parseval]
    simp [hf,sq]
  calc
    _ = ∑ χ, T ψ * ‖coefficient f χ‖^2 := by rw [← mul_sum,he]; unfold T; ring
    _ ≤ ∑ χ, T χ * ‖coefficient f χ‖^2 :=
      sum_le_sum fun χ h => mul_le_mul_of_nonneg_right (hψ _ h) (sq_nonneg _)
    _ = _ := by
      simp only [T,sum_mul]
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro g _
      simpa only [shift_coeff,norm_mul,mul_pow] using parseval (fun h => f g * f h - f (g+h))

end Labelling

end

end PerfectCovers
