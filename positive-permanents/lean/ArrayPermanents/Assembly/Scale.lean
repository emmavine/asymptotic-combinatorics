module

public import ArrayPermanents.Assembly.Estimates

@[expose] public section

/-! Comparison of the three inverse powers used in the assembly. -/

namespace ArrayPermanents.Assembly

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Bundles Caps Multi

variable {d n k q : ℕ} {w : Weights d n} {u : Bundle d n}
  {A : Finset (Bundle d n)} {α ε δ t C R : ℝ}


theorem power_compare (hn : 0 < n) (hq : q ≤ d) (hC : 0 ≤ C) :
    C / (n:ℝ)^d ≤ C / (n:ℝ)^q := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ hn' hq)

theorem power_root (hd : 4 ≤ d) (hn : 0 < n) (hq : d-3 ≤ q) (hC : 0 ≤ C) :
    C/(n:ℝ)^q ≤ C/Real.sqrt ((n:ℝ)^(d-2)) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply div_le_div_of_nonneg_left hC (by positivity)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by rw [← pow_mul]; exact pow_le_pow_right₀ hn' (by omega)⟩

theorem root_count (hd : 4 ≤ d) (hn : 0 < n) (R : ℝ) :
    2*n*(R/Real.sqrt ((n:ℝ)^d)) = 2*R/Real.sqrt ((n:ℝ)^(d-2)) := by
  have he : (n:ℝ)^d = (n:ℝ)^2 * (n:ℝ)^(d-2) := by rw [← pow_add,show 2+(d-2) = d by omega]
  rw [he,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  field_simp

theorem power_count (hd : 4 ≤ d) (hn : 0 < n) (hR : 0 ≤ R) :
    2*n*(R/(n:ℝ)^d) ≤ 2*R/(n:ℝ)^(d-2) := by
  refine le_trans ?_ (power_compare hn (show d-2 ≤ d-1 by omega)
    (by positivity : 0 ≤ 2*R))
  have he : (n:ℝ)^d = (n:ℝ)^(d-1) * n := by rw [← pow_succ,show d-1+1 = d by omega]
  rw [he]
  field_simp
  exact le_rfl

theorem correction_bound (hd : 4 ≤ d) (hn : 0 < n) (hw : Polystochastic w) (hk : k ≤ n) :
    |correction w k| ≤ 1/(n:ℝ)^(d-3) := by
  have ht : (k.descFactorial 2:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (Nat.descFactorial_le_pow k 2).trans (Nat.pow_le_pow_left hk 2)
  rw [correction,abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg hw.density_nonneg,abs_of_nonneg (by positivity : 0 ≤ (k.descFactorial 2:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ)^(d-1))]
  have hh : density w * (k.descFactorial 2:ℝ) ≤ (n:ℝ)^2 :=
    (mul_le_of_le_one_left (by positivity) (hw.density_le_one (by omega) hn)).trans ht
  refine (div_le_div_of_nonneg_right hh (by positivity)).trans ?_
  rw [show (n:ℝ)^(d-1) = (n:ℝ)^2 * (n:ℝ)^(d-3) by
    rw [← pow_add,show 2+(d-3) = d-1 by omega]]
  field_simp
  norm_num

theorem Bounds.center_bound (h : Bounds w A α ε C R δ) (hC : 0 < C) :
    ‖sector w n ⌊α*n⌋₊ (origin d n) - 1‖ ≤ (C+1)/(n:ℝ) := by
  have hd := h.dim
  have hn := h.size
  have hh := correction_bound hd hn h.valid (le_refl n)
  have he : ‖(correction w n:ℂ)‖ = |correction w n| := by rw [Complex.norm_real,Real.norm_eq_abs]
  rw [add_div]
  refine (norm_le_norm_sub_add _ (correction w n:ℂ)).trans
    (add_le_add ((h.center n le_rfl).trans ?_) ?_)
  · simpa only [pow_one] using power_compare hn (show 1 ≤ d-2 by omega) hC.le
  rw [he]
  refine hh.trans ?_
  simpa only [pow_one] using power_compare hn (show 1 ≤ d-3 by omega) zero_le_one

end

end ArrayPermanents.Assembly
