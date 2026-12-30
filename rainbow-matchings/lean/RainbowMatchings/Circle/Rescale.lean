module

public import RainbowMatchings.Model.Transport

@[expose] public section

/-! A colour dilation paid for by a single factor of the mean. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model

namespace Circle

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

def rescale (z : ℂ) (w : Plane n) : Plane n :=
  Laws.linear w • Laws.center n + z • (w - Laws.linear w • Laws.center n)

theorem rescale_bound (hn : 0 < n) {z : ℂ} (hz : ‖z‖ ≤ 5/4) (w : Plane n) :
    ‖writeVec (rescale z w)‖ * ‖Laws.linear w‖ ≤ ‖writeVec w‖^2 := by
  let v := w - Laws.linear w • Laws.center n
  have hp : herm (Laws.center n) v = 0 := by
    unfold v
    rw [herm_sub,herm_right,herm_self,Laws.center_energy hn,Complex.ofReal_one,
      mul_one,ArrayPermanents.Bundles.origin_herm,sub_self]
  have hw : energy w = ‖Laws.linear w‖^2 + energy v := by
    have H := energy_orth_scaled hp (Laws.linear w) 1
    rw [Laws.center_energy hn,mul_one,norm_one,one_pow,one_mul,one_smul] at H
    simpa only [v,add_sub_cancel] using H
  have ht : energy (rescale z w) ≤ 2*energy w - ‖Laws.linear w‖^2 := by
    rw [show rescale z w = Laws.linear w • Laws.center n + z • v from rfl,
      energy_orth_scaled hp,Laws.center_energy hn,mul_one,hw]
    have hn' : 0 ≤ energy v := by rw [← norm_write_sq]; positivity
    have hz' : ‖z‖^2 ≤ 2 := by nlinarith [norm_nonneg z]
    linarith [mul_le_mul_of_nonneg_right hz' hn']
  rw [← sq_le_sq₀ (by positivity) (sq_nonneg _),mul_pow,norm_write_sq,norm_write_sq]
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖Laws.linear w‖),
    sq_nonneg (energy w - ‖Laws.linear w‖^2)]

theorem tr_rescale (χ : Coloring n) (x w : Plane n) (z : ℂ) :
    tr χ x x (rescale z w) =
      Laws.linear x^2 * Laws.linear w +
        z * (tr χ x x w - Laws.linear x^2 * Laws.linear w) := by
  have he : Laws.linear x ^ 2 * Laws.linear w =
      ∑ i, ∑ j, (x i / (Real.sqrt n : ℂ)) * (x j / (Real.sqrt n : ℂ)) * Laws.linear w := by
    rw [pow_two,show Laws.linear x = ∑ i, x i / (Real.sqrt n : ℂ) from rfl,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,sum_mul]
  rw [he,tr,tr]
  simp only [rescale,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Laws.center,
    ← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Circle

end

end RainbowMatchings
