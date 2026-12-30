module

public import PositivePermanents.Mixture.Statement
public import ArrayPermanents.Law.Products

@[expose] public section

/-! The mixture preserves line sums and has an explicit quadratic density. -/

namespace PositivePermanents.Mixture

open Finset ArrayPermanents
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {w : Weights d n} {ρ : ℝ}

@[simp] theorem mix_one (w : Weights d n) : mix w 1 = w := by ext x; simp [mix]

@[simp] theorem mix_zero (w : Weights d n) : mix w 0 = fun _ => 1/(n:ℝ) := by
  ext x; simp [mix]

@[simp] theorem curve_one (w : Weights d n) : curve w 1 = multiplier w := by
  simp [curve,multiplier]

theorem mix_valid (hn : 0 < n) (hw : Polystochastic w) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    Polystochastic (mix w ρ) := by
  constructor
  · intro x
    exact add_nonneg (mul_nonneg hρ (hw.nonneg x))
      (div_nonneg (sub_nonneg.mpr hr) (by positivity))
  intro i x
  simp only [mix,sum_add_distrib,← mul_sum,hw.line,mul_one,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  ring

theorem density_mix (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (ρ : ℝ) :
    density (mix w ρ) = ρ^2*density w + (1-ρ^2)/n := by
  have he (x : Cell d n) : mix w ρ x ^ 2 =
      ρ^2 * w x ^ 2 + (2*ρ*((1-ρ)/n)) * w x + ((1-ρ)/n)^2 := by
    unfold mix
    ring
  have hc : ((univ : Finset (Cell d n)).card:ℝ) = (n:ℝ)^(d-1)*n := by
    simp [Cell,Fintype.card_fun,← pow_succ,Nat.sub_add_cancel hd]
  rw [density,density]
  simp only [he,sum_add_distrib,← mul_sum,hw.mass hd hn,sum_const,nsmul_eq_mul,hc]
  field_simp
  ring

theorem constant_valid (d : ℕ) (hn : 0 < n) :
    Polystochastic (fun _ : Cell d n => 1/(n:ℝ)) := by
  refine ⟨fun _ => by positivity,fun i x => ?_⟩
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

end

end PositivePermanents.Mixture
