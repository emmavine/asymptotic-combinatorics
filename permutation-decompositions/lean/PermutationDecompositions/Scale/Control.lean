module

public import PermutationDecompositions.Scale.Degree

@[expose] public section

/-! Polynomial loss on degree and energy. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Decomp Filter

namespace Scale

variable {P r N D w : ℕ} {L : ℝ}

theorem growth_transfer {p : ℕ} (hr : r ≤ w^2) :
    (r:ℝ)^p ≤ (w:ℝ)^((2*p:ℕ) : ℝ) := by
  rw [Real.rpow_natCast,pow_mul]
  exact_mod_cast Nat.pow_le_pow_left hr p

theorem degree (h : Growth P r N D L) (hr : r ≤ w^2) :
    (D : ℝ) ≤ (w:ℝ)^((2*P:ℕ) : ℝ) := by
  refine le_trans ?_ (growth_transfer (p := P) hr)
  exact_mod_cast h.degree

theorem gap (hr0 : 16 ≤ r) (h : Growth P r N D L) (hr : r ≤ w^2) :
    2 * D * L * (w:ℝ)^(-((2*(5*P+5):ℕ) : ℝ)) ≤ 1 := by
  have hw : 0 < (w:ℝ) := by
    exact_mod_cast (show 0 < w from Nat.pos_of_ne_zero (by rintro rfl; norm_num at hr; omega))
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  have hd : (D : ℝ) ≤ (r:ℝ)^P := by exact_mod_cast h.degree
  rw [Real.rpow_neg hw.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  apply le_trans _ (growth_transfer (p := 5*P+5) hr)
  calc
    _ ≤ 2 * D * (r:ℝ)^(4*P+4) := mul_le_mul_of_nonneg_left h.energy (by positivity)
    _ ≤ (r:ℝ) * (r:ℝ)^P * (r:ℝ)^(4*P+4) := by gcongr
    _ = _ := by
      conv_lhs => lhs; lhs; rw [← pow_one (r:ℝ)]
      rw [← pow_add,← pow_add,show 1+P+(4*P+4) = 5*P+5 by omega]

end Scale

end

end PermutationDecompositions
