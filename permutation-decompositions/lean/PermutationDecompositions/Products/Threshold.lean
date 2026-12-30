module

public import PermutationDecompositions.Products.Growth

@[expose] public section

/-! Incident moves of one coordinate. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Products

variable {r p : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {G : ∀ i, SimpleGraph (X i)} {d : Fin r → ℕ}

variable {C η : ℝ}

theorem factor_size (hr : 3 ≤ r) (hp : C ≤ (p:ℝ))
    (hm : ∀ i, (Fintype.card (X i) : ℝ) ≤ (r:ℝ)^C) :
    ∀ i, Fintype.card (X i) ≤ r^p := by
  intro i
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have he := (hm i).trans (Real.rpow_le_rpow_of_exponent_le hr1 hp)
  rw [Real.rpow_natCast] at he
  exact_mod_cast he

theorem room_threshold {D : ℕ} (hD : 0 < D)
    (h : ∀ i, (d i:ℝ) ≤ (D:ℝ)^(1-η)) (hd : 3402 ≤ (D:ℝ)^η) :
    ∀ i, 2 * 1701 * d i ≤ D := by
  intro i
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hb := mul_le_mul hd (h i) (Nat.cast_nonneg _) (by positivity)
  rw [Scale.size_product hD'] at hb
  norm_num
  exact_mod_cast hb

theorem incidence_threshold {D : ℕ} (h : ∀ i, (d i:ℝ) ≤ (D:ℝ)^(1-η)) :
    ∀ i, (d i:ℝ) ≤ ((p+1:ℕ):ℝ) * (D:ℝ)^(1-η) := by
  intro i
  refine (h i).trans (le_mul_of_one_le_left (by positivity) ?_)
  exact_mod_cast (show 1 ≤ p+1 by omega)

end Products

end

end PermutationDecompositions
