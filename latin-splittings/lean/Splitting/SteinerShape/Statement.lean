module

/- Adapted from ProperPlex/SteinerArithmetic/Statement.lean of the library ProperPlex. -/

public import ProperPlex.Targets.Regular
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# A phase sum on Steiner triple systems

Phases are measured in turns. Both subtractions in the definition of the
denominator are performed in the natural numbers.
-/

@[expose] public section

namespace Splitting.SteinerShape

open Finset ProperPlex

abbrev rho (n : ℕ) := (n - 1) / 2

abbrev q (n : ℕ) := rho n - 1

/-- Input data for the signed degree calculation. -/
structure Data {n : ℕ} (B : System n) (K : ℕ) where
  hB : IsSteiner B
  hK : 1 ≤ K
  hn : 10 ^ 12 * K ≤ n
  φ : Fin n → ℝ
  J : ℤ
  j : ↥B → ℤ
  hmod : ∀ e, ∃ z : ℤ, cellSum (steiner B) φ e = (j e : ℝ) / (q n : ℝ) + z
  hstar : ∀ v, starSum (steiner B) j v = J
  hs : (∑ e, (j e).natAbs) ≤ n * K

variable {n K : ℕ} {B : System n} (d : Data B K)

/-- Total absolute weight in the star of v. -/
def Data.mass (v : Fin n) : ℕ := starSum (steiner B) (fun e => (d.j e).natAbs) v

def Data.Good (v : Fin n) : Prop := d.mass v ≤ 100 * K

/-- The uniform approximation needed from the moment argument. -/
structure Rounding where
  a : Fin n → ℤ
  ξ : Fin n → ℝ
  heq : ∀ v, d.φ v = (a v : ℝ) / 18 + ξ v
  small : ∀ v, |ξ v| ≤ 1 / 1000

def Rounding.res {d : Data B K} (r : Rounding d) (v : Fin n) : ZMod 18 := r.a v

/-- Reduction to the sum of the residues and the sum of the errors. -/
theorem sum_of_rounding (r : Rounding d)
    (hres : (∑ v, r.res v) = 0)
    (hξ : (∑ v, r.ξ v) = (d.J : ℝ) / (q n : ℝ)) :
    ∃ z : ℤ, (∑ v, d.φ v) = (d.J : ℝ) / (q n : ℝ) + z := by
  unfold Rounding.res at hres
  rw [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd] at hres
  obtain ⟨z, hz⟩ := hres
  refine ⟨z, ?_⟩
  simp_rw [r.heq]
  rw [sum_add_distrib, hξ, ← sum_div, ← Int.cast_sum, hz]
  push_cast
  ring

end Splitting.SteinerShape
