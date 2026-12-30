module

public import PositivePermanents.Cyclic.Example
public import PositivePermanents.Noise.Bounds

@[expose] public section

/-! Two disjoint cyclic layers with a tunable mixing weight. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema Real

namespace Layers

variable {d n : ℕ} [NeZero n] {a : Labels d n (ZMod n)} {p : ℝ}

def sheet (a : Labels d n (ZMod n)) (y : ZMod n) : Weights d n :=
  fun x => if defect a x = y then 1 else 0

def blend (a : Labels d n (ZMod n)) (p : ℝ) : Weights d n :=
  fun x => (1-p)*sheet a 0 x + p*sheet a 1 x

theorem sheet_valid (ha : Regular a 1) (y : ZMod n) : Polystochastic (sheet a y) := by
  refine ⟨fun x => by unfold sheet; split <;> norm_num,?_⟩
  intro i x
  let z := y - ∑ j ∈ univ.erase i, a j (x j)
  have he (t : Fin n) : defect a (Function.update x i t) = y ↔ a i t = z := by
    rw [defect_update,← eq_sub_iff_add_eq]
  simp only [sheet,he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  norm_cast
  have hh := ha i z
  unfold fibre at hh
  convert! hh using 2
  ext t
  simp

theorem blend_valid (ha : Regular a 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Polystochastic (blend a p) := by
  have h₀ := sheet_valid ha 0
  have h₁ := sheet_valid ha 1
  refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (h₀.nonneg x))
    (mul_nonneg hp (h₁.nonneg x)),?_⟩
  intro i x
  simp only [blend,sum_add_distrib,← mul_sum,h₀.line,h₁.line,mul_one,sub_add_cancel]

theorem density_blend (hd : 0 < d) (ha : Regular a 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    1-2*p ≤ density (blend a p) := by
  have hn := NeZero.pos n
  have hu (x) : (1-p)^2*sheet a 0 x ≤ blend a p x ^ 2 := by
    have hh : sheet a 0 x ^ 2 = sheet a 0 x := by unfold sheet; split <;> norm_num
    have hs := sheet_valid ha 0
    rw [← hh,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hp') (hs.nonneg _))
      (le_add_of_nonneg_right (mul_nonneg hp ((sheet_valid ha 1).nonneg _))) _
  have hx := sum_le_sum (s:=univ) (fun x _ => hu x)
  rw [← mul_sum,(sheet_valid ha 0).mass hd hn] at hx
  rw [density,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg p] : 1-2*p ≤ (1-p)^2)
    (by positivity)).trans hx

end Layers

end

end PositivePermanents
