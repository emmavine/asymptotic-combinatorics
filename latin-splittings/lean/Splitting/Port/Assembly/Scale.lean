module

/- Adapted from ProperPlex/Assembly/Scale.lean of the library ProperPlex. -/

public import Splitting.Port.Tails.Main

/-! # Final order, exponential losses and grid normalization -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K L η : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

/-- Additional order required after fixing the constants of the low-box estimate. -/
def massOrder (m : ℕ) (L η : ℝ) : ℕ :=
  max ⌈cost L + 100⌉₊ ⌈9 * (400 * (m : ℝ) + 1) / η⌉₊

theorem massOrder_cost (hR : massOrder m L η ≤ r) : cost L + 100 ≤ r :=
  (Nat.le_ceil _).trans (by exact_mod_cast (max_le_iff.mp hR).1)

theorem gain_quarter (hh : cost L + 100 ≤ (r : ℝ)) :
    Real.exp (-(r : ℝ)) ≤ gain L / 4 := by
  have he : Real.exp (cost L - r) ≤ Real.exp (-100) :=
    Real.exp_le_exp.mpr (by linarith only [hh])
  have ha : 16 ≤ Real.exp 100 := by linarith only [Real.add_one_le_exp 100]
  have hb : Real.exp (-100) ≤ 1 / 16 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ha
  rw [gain, le_div_iff₀' (by norm_num)]
  rw [le_div_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add, add_comm, ← sub_eq_add_neg]
  linarith only [he, hb]

theorem massOrder_density (hη : 0 < η) (hR : massOrder m L η ≤ r) :
    9 * (400 * (m : ℝ) + 1) ≤ η * r := by
  rw [mul_comm η, ← div_le_iff₀ hη]
  exact (Nat.le_ceil _).trans (by exact_mod_cast (max_le_iff.mp hR).2)

theorem massOrder_volume (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hη : 0 < η) (hR : massOrder m L η ≤ r) :
    (400 * (m : ℝ) + 1) * n * r ≤ η * Fintype.card E := by
  have he : (n : ℝ) ^ 2 ≤ 9 * (Fintype.card E : ℝ) := by exact_mod_cast hg.size_lo
  have hj : 9 * (400 * (m : ℝ) + 1) * r ≤ η * n := by
    calc
      _ ≤ η * r * r := mul_le_mul_of_nonneg_right (massOrder_density hη hR) (Nat.cast_nonneg _)
      _ = η * (r : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((growth_of_scale hs).pow_le 2 (by decide)) hη.le
  linarith only [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg n), mul_le_mul_of_nonneg_left he hη.le]

theorem mass_grid (hs : Scale n r) (hv : Fintype.card V ≤ 3 * n) (b : Fin m) :
    Real.exp (-(400 * (m : ℝ) + 1) * n * r) * Fintype.card (Domain b V (modulus n)) ≤
      Real.exp (-(r : ℝ)) := by
  refine (mul_le_mul_of_nonneg_left (domain_exp hs hv b) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (growth_of_scale hs).n_one (Nat.cast_nonneg r)]

end ProperPlex.Fourier

end
