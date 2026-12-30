module

public import SteinerMaxima.Profiles.Contribution
public import SteinerMatchings.Saturation.Transfer

@[expose] public section

/-! Exponential upper bounds and their quantitative converses. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions SteinerMatchings.Saturation
open SteinerMatchings.Signs (av av_mono av_mul av_add av_const av_sub)
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {E : System n} {v u : Vec (Fin n)} {w : Table d n} {ε ξ δ γ τ : ℝ}

theorem power_le_exp {b : ℝ} (hb : 0 ≤ b) (d k : ℕ) :
    Real.exp (beta d) * b^k ≤ Real.exp (beta d + k*(b-1)) := by
  rw [Real.exp_add,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb
    (by linarith [Real.add_one_le_exp (b-1)] : b ≤ Real.exp (b-1)) _) (Real.exp_pos _).le

theorem exp_penalty (x : ℝ) : Real.exp x * (1-x) ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  linarith

theorem exp_upper {x : ℝ} (hτ : 0 < τ) (hu : τ ≤ 1) (hx : x ≤ τ/2) :
    Real.exp x ≤ 1+τ := by
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-x)
  exact (exp_penalty x).trans (by nlinarith [mul_le_mul_of_nonneg_left hx hτ.le])

theorem exp_inverse {x : ℝ} (hg : 0 < γ) (hu : γ ≤ 1/2) (hx : 1-γ ≤ Real.exp x) :
    -2*γ ≤ x := by
  by_contra! h
  have he := mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ 1-x)
  have hh := he.trans (exp_penalty x)
  nlinarith [mul_lt_mul_of_pos_left h (by linarith : 0 < 1-γ)]

theorem penalty_bounds {x b L T : ℝ} (hd : 3 ≤ d) (hb : b ≤ γ) (hb' : b ≤ τ)
    (hg : 0 < γ) (hu : γ ≤ 1/2) (ht : 0 < τ) (ht' : τ ≤ 1) (hL : 0 ≤ L)
    (hp : L + d*x ≤ b) (hT : T ≤ Real.exp x) :
    T ≤ 1+τ ∧ T ≤ 1+γ ∧ (1-γ ≤ T → L ≤ 8*d*γ) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨hT.trans (exp_upper ht ht' ?_), hT.trans (exp_upper hg (by linarith) ?_), ?_⟩
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < (d:ℝ))
    nlinarith
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < (d:ℝ))
    nlinarith
  · intro hm
    have hh := exp_inverse hg hu (hm.trans hT)
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)]

theorem choose_margin (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1/32 ∧ ∀ d : ℕ, 3 ≤ d → d ≤ 4 → Margin d δ γ := by
  let g := min (1/32:ℝ) (min (δ^2/8) (δ/2048))
  have hg : 0 < g := by unfold g; positivity
  have hh : g ≤ 1/32 := min_le_left _ _
  have hx : g ≤ δ^2/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hy : g ≤ δ/2048 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨g,hg,hh,?_⟩
  intro b hl hu
  refine ⟨hg,hh,by linarith,by linarith,?_⟩
  interval_cases b <;> norm_num <;> linarith

end

end SteinerMaxima.Profiles
