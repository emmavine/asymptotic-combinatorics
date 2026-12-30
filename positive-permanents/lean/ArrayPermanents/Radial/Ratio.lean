module

public import ArrayPermanents.Radial.Factors

@[expose] public section

/-! Switching between total and block factorials costs at most one. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Caps
open NearTransversals.OneBlock (normalize_vector)

namespace Radial

variable {d n : ℕ} {u v z : Bundle d n} {w : Weights d n} {A : Finset (Bundle d n)}
  {α ε δ : ℝ}

theorem factorial_bound (d n : ℕ) :
    (d*n).factorial ≤ d^(d*n)*n.factorial^d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : d ≤ d*(n+1) := by rw [Nat.mul_succ]; omega
    rw [← Nat.factorial_mul_descFactorial hd,Nat.mul_succ,Nat.add_sub_cancel]
    refine (Nat.mul_le_mul ih (Nat.descFactorial_le_pow _ _)).trans_eq ?_
    rw [Nat.factorial_succ,pow_add,← Nat.mul_succ,mul_pow,mul_pow,Nat.succ_eq_add_one]
    ring

theorem factorial_cst (d n : ℕ) :
    ((d*n).factorial:ℝ) ≤ (cst d)^n * (cst d)^n * (n.factorial:ℝ)^d := by
  have he : cst d ^ n * cst d ^ n = (d:ℝ)^(d*n) := by
    rw [← sq,cst,← pow_mul _ d n,← pow_mul,Nat.mul_comm (d*n) 2,pow_mul,sq_sqrt (Nat.cast_nonneg _)]
  rw [he]
  exact_mod_cast factorial_bound d n

theorem amplified_poly {G : Point d n → ℂ} (hg : Poly G) : Poly (amplified G) :=
  (NearTransversals.Contour.Poly.const _).mul hg

theorem pair_scale (G P : Point d n → ℂ) :
    Localization.bracket (d*n) (amplified G) (amplified P) * ((d*n).factorial:ℂ) =
      (cst d:ℂ)^n * (cst d:ℂ)^n * (n.factorial:ℂ)^d * pair G P := by
  let c := (cst d:ℂ)^n
  have he : original (amplified G) (amplified P) = fun z => c*c*original G P z := by
    funext z
    simp only [amplified,original,c,map_mul,map_pow,Complex.conj_ofReal]
    ring
  rw [Localization.bracket,he,MeasureTheory.integral_const_mul,pair]
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hf : ((d*n).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf' : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  unfold c
  field_simp

theorem pair_le (hd : 0 < d) (G P : Point d n → ℂ) :
    ‖pair G P‖ ≤ ‖Localization.bracket (d*n) (amplified G) (amplified P)‖ := by
  have hp := cst_pos hd
  have hh := congrArg norm (pair_scale G P)
  simp only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp] at hh
  have hf : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  apply (mul_le_mul_iff_right₀ (by positivity :
    0 < cst d ^ n * cst d ^ n * (n.factorial:ℝ)^d)).mp
  rw [← hh,mul_comm]
  exact mul_le_mul_of_nonneg_right (factorial_cst d n) (norm_nonneg _)

end Radial

end

end ArrayPermanents
