module

public import LatinPlexes.SliceCounting.Marked

@[expose] public section

/-! Explicit finite comparisons for the perturbation and the two normalization factors. -/

namespace LatinPlexes.SliceLimit

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {N : ℕ} {a b : Fin N} {i : Fin 3} {T : Array3 N}

open LatinPlexes.SliceRedistribution LatinPlexes.SliceCounting

variable {k h : ℕ}

theorem exp_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.exp (-(2*x)) ≤ 1-x := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
  nlinarith [mul_nonneg hx (show 0 ≤ 1/2-x by linarith)]

theorem retention_bound (hn : 4 ≤ N) (hk : k ≤ N) :
    Real.exp (-6) ≤ retention N ^ k := by
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
  have h1 := exp_lower (x := 1/(N:ℝ)) (by positivity) ((div_le_iff₀ hp).mpr (by linarith))
  have h2 := exp_lower (x := 2/(N:ℝ)) (by positivity) ((div_le_iff₀ hp).mpr (by linarith))
  have hl : Real.exp (-6/(N:ℝ)) ≤ retention N := by
    rw [show -6/(N:ℝ) = -(2*(1/(N:ℝ))) + -(2*(2/(N:ℝ))) by ring,Real.exp_add]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le ((Real.exp_pos _).le.trans h1)
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hl k)
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,le_div_iff₀ hp]
  linarith

def cost (h : ℕ) : ℝ := 2^h * (h.factorial : ℝ)^3

theorem cost_pos (h : ℕ) : 0 < cost h := by
  have hh := Nat.factorial_pos h
  unfold cost
  positivity

theorem scale_identity (hn : 0 < N) (hh : h ≤ N) :
    latinFactor N (N-h) * (h.factorial:ℝ)^3 =
      latinFactor N N * (N:ℝ)^h * (N.descFactorial h:ℝ) := by
  have h1 : (h.factorial:ℝ) * N.descFactorial (N-h) = N.factorial := by
    have hh' := Nat.factorial_mul_descFactorial (Nat.sub_le N h)
    rw [Nat.sub_sub_self hh] at hh'
    exact_mod_cast hh'
  have h2 : ((N-h).factorial:ℝ) * N.descFactorial h = N.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hh
  have h3 : (N:ℝ)^N = (N:ℝ)^(N-h) * (N:ℝ)^h := by
    rw [← pow_add,Nat.sub_add_cancel hh]
  have hp := Nat.factorial_pos (N-h)
  have hd := Nat.descFactorial_pos.mpr hh
  unfold latinFactor NearTransversals.falling
  rw [Nat.descFactorial_self,div_mul_eq_mul_div,← mul_pow,mul_comm (N.descFactorial (N-h) : ℝ),
    h1,← h2,h3]
  field_simp

theorem falling_bound (hh : 2*h ≤ N) :
    (N:ℝ)^h ≤ 2^h * (N.descFactorial h : ℝ) := by
  have ht : N ≤ 2*(N+1-h) := by omega
  have hh' : N^h ≤ 2^h * N.descFactorial h := by
    calc
      _ ≤ (2*(N+1-h))^h := Nat.pow_le_pow_left ht _
      _ = 2^h * (N+1-h)^h := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N h)
  exact_mod_cast hh'

theorem scale_bound (hn : 0 < N) (hh : 2*h ≤ N) :
    ((N:ℝ)^2)^h * latinFactor N N ≤ cost h * latinFactor N (N-h) := by
  have hu : 0 ≤ latinFactor N N := by unfold latinFactor NearTransversals.falling; positivity
  calc
    _ = (N:ℝ)^h * (N:ℝ)^h * latinFactor N N := by rw [pow_two,mul_pow]
    _ ≤ (2^h * (N.descFactorial h : ℝ)) * (N:ℝ)^h * latinFactor N N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (falling_bound hh) (by positivity)) hu
    _ = 2^h * (latinFactor N N * (N:ℝ)^h * (N.descFactorial h : ℝ)) := by ring
    _ = _ := by
      rw [← scale_identity hn (show h ≤ N by omega),cost]
      ring

end

end LatinPlexes.SliceLimit
