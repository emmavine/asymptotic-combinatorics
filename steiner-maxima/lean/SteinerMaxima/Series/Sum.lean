module

public import SteinerMaxima.Series.Basic

@[expose] public section

/-! Evaluation of the convergent scalar series in both arities. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Series

theorem single_sum (c t : ℝ) :
    HasSum (fun j => single c j * t^j) (Real.exp (c*t)) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp (c*t)).congr_fun ?_
  intro j
  simp only [single, mul_pow]
  ring

theorem even_sum (s t : ℝ) :
    HasSum (fun j => even s j * t^j) (Real.exp (s*t^2)) := by
  let f : ℕ → ℕ := fun i => 2*i
  have hf : Function.Injective f := by intro i j h; unfold f at h; omega
  have hz : ∀ i ∉ Set.range f, even s i * t^i = 0 := by
    intro i hi
    have he : ¬ i%2 = 0 := fun h => hi ⟨i/2, by unfold f; omega⟩
    simp [even,he]
  refine (hf.hasSum_iff hz).mp ?_
  refine (single_sum s (t^2)).congr_fun ?_
  intro j
  simp [Function.comp_def, even, f, pow_mul]

theorem sum (c e t : ℝ) :
    HasSum (fun j => coef c e j * t^j) (Real.exp (c*t-3*e*t^2)) := by
  let f (i : ℕ) := even (-3*e) i * t^i
  let g (i : ℕ) := single c i * t^i
  have hf : HasSum f (Real.exp (-3*e*t^2)) := even_sum _ _
  have hg : HasSum g (Real.exp (c*t)) := single_sum _ _
  have hs := summable_norm_sum_mul_range_of_summable_norm hf.summable.norm hg.summable.norm
  have he := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf.summable.norm hg.summable.norm
  rw [hf.tsum_eq, hg.tsum_eq, ← Real.exp_add, show -3*e*t^2+c*t = c*t-3*e*t^2 by ring] at he
  rw [he]
  refine hs.of_norm.hasSum.congr_fun ?_
  intro j
  rw [coef, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h : t^i * t^(j-i) = t^j := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  unfold f g
  rw [← h]
  ring

def bonus (d : ℕ) : ℝ := if d = 3 then 1 else 0

def factor (d : ℕ) := Real.exp (((d:ℝ)-1)/2 - if d = 3 then (1:ℝ)/3 else 0)

lemma factor_sum {d : ℕ} (h : 3 ≤ d) (h' : d ≤ 4) :
    HasSum (fun j => coef (d.choose 2) (bonus d) j * ((d:ℝ)⁻¹)^j) (factor d) := by
  have he : ((d:ℝ)-1)/2 - (if d = 3 then (1:ℝ)/3 else 0) =
      (d.choose 2:ℝ)*(d:ℝ)⁻¹ - 3 * bonus d * ((d:ℝ)⁻¹)^2 := by
    interval_cases d <;> norm_num [bonus, Nat.choose]
  rw [factor, he]
  exact sum _ _ _

end Series

end

end SteinerMaxima
