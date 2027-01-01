module

public import LatinPlexes.Mean.Coefficients

@[expose] public section

/-! The change of sign controls the normalized weight of all remaining diagonals. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot Tensor Fibres

namespace Mean

variable {n r k : ℕ} {L : Square n} {D : Finset (Entry (r*n))}

def rest (L : Square n) (r k : ℕ) (b t : ℝ) : ℝ :=
  (∑ D ∈ lifted L r k with ¬Fibres.Small D, product t D) / (b * volume n r k)

theorem split (L : Square n) (r k : ℕ) (b t : ℝ) :
    normal L r k b t = Series.value (coeff L r k b) t + rest L r k b t := by
  rw [series_eq,rest,good,normal,← add_div,sum_filter_add_sum_filter_not]

theorem even (f : ℕ → ℝ) (t : ℝ) : Series.value f (-t) = Series.value f t := by
  simp [Series.value]

theorem rest_control (hr : 1 ≤ r) (L : Square n) {b t : ℝ}
    (hw : 0 < b * volume n r k) (ht : 0 ≤ t) (ht' : t < radius r) :
    0 ≤ rest L r k b t ∧
    16*t^3 * rest L r k b t ≤ normal L r k b (-t) - normal L r k b t := by
  have ha : (1+16*t^3) * rest L r k b t ≤ rest L r k b (-t) := by
    unfold rest
    rw [← mul_div_assoc,mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun D hD => ?_) hw.le
    exact change_large hr (mem_filter.mp hD).1 ht ht' (mem_filter.mp hD).2
  constructor
  · exact div_nonneg (sum_nonneg fun D hD => product_nonneg hr
      (mem_filter.mp hD).1 (by rwa [abs_of_nonneg ht])) hw.le
  · rw [split,split,even]
    linarith

theorem series_error (hn : 1 ≤ n) (hr : 1 ≤ r) (hk : k ≤ r*n) (hL : IsLatin L)
    {b δ t : ℝ} (hb : 1 ≤ b) (htest : Test L r k b δ) (ht : 0 < t) (ht' : t < radius r) :
    |Series.value (coeff L r k b) t - Real.exp (beta r - alpha r * t^2)| ≤ δ * (1+1/(8*t^3)) := by
  have hw := mul_pos (show 0 < b by linarith) (Assembly.volume_pos hn hr hk)
  obtain ⟨hl,hu⟩ := rest_control hr L hw ht.le ht'
  have h := estimate hn hr hL htest (t:=t) (by rwa [abs_of_pos ht])
  have hm := estimate hn hr hL htest (t:=-t) (by rwa [abs_neg,abs_of_pos ht])
  rw [neg_sq] at hm
  have he : rest L r k b t ≤ δ/(8*t^3) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(abs_le.mp h).1,(abs_le.mp hm).2]
  rw [split] at h
  rw [mul_add,mul_one,← mul_div_assoc,mul_one]
  rw [abs_le] at h ⊢
  constructor <;> linarith

end Mean

end

end LatinPlexes
