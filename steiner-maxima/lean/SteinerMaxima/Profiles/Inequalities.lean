module

public import SteinerMaxima.Profiles.Skeleton

@[expose] public section

/-! Explicit inequalities for the finite powers and their logarithmic costs. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {τ : ℝ}

def beta (d : ℕ) : ℝ := ((d:ℝ)-1)/2

def pairs (d : ℕ) : ℝ := (d.choose 2 : ℝ)

theorem pairs_eq (hd : 3 ≤ d) (hu : d ≤ 4) : pairs d = d * beta d := by
  interval_cases d <;> norm_num [pairs,beta,Nat.choose]

theorem pairs_bounds (hd : 3 ≤ d) (hu : d ≤ 4) : 0 ≤ pairs d ∧ pairs d ≤ 6 := by
  interval_cases d <;> norm_num [pairs,Nat.choose]

theorem beta_bounds (hd : 3 ≤ d) (hu : d ≤ 4) : 0 ≤ beta d ∧ beta d ≤ 2 := by
  interval_cases d <;> norm_num [beta]

theorem exp_lower {z : ℝ} (hz : -1/2 ≤ z) : Real.exp (z-2*z^2) ≤ 1+z := by
  have hh := Real.add_one_le_exp (-(z-2*z^2))
  rw [Real.exp_neg] at hh
  have he : 1 ≤ (1+z)*(1 + -(z-2*z^2)) := by
    nlinarith [mul_nonneg (sq_nonneg z) (by linarith : 0 ≤ 1+2*z)]
  have he' := he.trans (mul_le_mul_of_nonneg_left (by linarith : 1 + -(z-2*z^2) ≤
    (Real.exp (z-2*z^2))⁻¹) (by linarith : 0 ≤ 1+z))
  rw [← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at he'
  exact he'

theorem power_lower (hd : 3 ≤ d) (hu : d ≤ 4) (hn : 16 ≤ n) (hk : d*k ≤ n)
    {b : ℝ} (hb : 1 - pairs d / n ≤ b) :
    Real.exp (-(72/(n:ℝ))) ≤ Real.exp (beta d) * b^k := by
  have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  obtain ⟨hl,hh⟩ := pairs_bounds hd hu
  have hc : (d:ℝ)*k ≤ n := by exact_mod_cast hk
  have hkn : (k:ℝ) ≤ n := by
    exact_mod_cast (show k ≤ n from (Nat.le_mul_of_pos_left k (by omega : 0 < d)).trans hk)
  let z := -(pairs d / n)
  have hz : -1/2 ≤ z := by
    have := (div_le_iff₀ hp).mpr (by linarith : pairs d ≤ 1/2*(n:ℝ))
    unfold z
    linarith
  have he : Real.exp (z-2*z^2) ≤ b := (exp_lower hz).trans (by unfold z; linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le he k)
    (Real.exp_pos (beta d)).le)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have h1 : 0 ≤ beta d + k*z := by
    unfold z
    rw [pairs_eq hd hu]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hc (beta_bounds hd hu).1]
  have h2 : (k:ℝ)*2*z^2 ≤ 72/(n:ℝ) := by
    unfold z
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : pairs d ^ 2 ≤ 36) (Nat.cast_nonneg k)]
  linarith

theorem wide (hτ : 0 < τ) (K : ℝ) : ∃ N : ℕ, ∀ n ≥ N, K ≤ τ*(n:ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (K/τ)
  refine ⟨N,?_⟩
  intro m hm
  rw [mul_comm,← div_le_iff₀ hτ]
  exact hN.le.trans (by exact_mod_cast hm)

end

end SteinerMaxima.Profiles
