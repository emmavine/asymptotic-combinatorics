module

public import SpectralFactors.Shares.Quotas

@[expose] public section

/-! Number of internal edges left for the ordinary rows. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real Budget Scale

namespace Shares

variable {R d r r₀ A B a m k : ℕ} {c : ℝ}

lemma residual (p : Plan R d r r₀ c) (h : A = B+a*d)
    (hj : Quota R c B k) : A-(k+a*r₀) = B-k+a*(rows R*r) := by
  have hh : a*r₀ + a*(rows R*r) = a*d := by rw [← Nat.mul_add,p.total]
  have hk := hj.le p
  omega

lemma residual_bound (p : Plan R d r r₀ c) (h : Quota R c m k) :
    m ≤ 2*(m-k) := by
  rcases lt_or_ge (m:ℝ) (small R) with hs|hs
  · rw [h.little hs]; omega
  have hb := (abs_le.mp (h.big hs)).2
  have hu : c+Scale.error R ≤ 1/2 := by
    linarith only [p.cap,(error_unit p.scale).trans p.low]
  have ht : (2:ℝ)*k ≤ m := by
    linarith only [hb,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have he : 2*k ≤ m := by exact_mod_cast ht
  omega

lemma mixed (p : Plan R d r r₀ c) (h : A = B+a*(rows R*r))
    (ha : small R ≤ A) (hb : (B:ℝ) < small R) :
    (B:ℝ) ≤ 2*Scale.error R*A := by
  have hn : 0 < a := by
    by_contra! hh
    have hh' : A = B := by simpa [Nat.eq_zero_of_le_zero hh] using h
    rw [hh'] at ha
    exact hb.not_ge ha
  have ht : rows R*r ≤ A := (Nat.le_mul_of_pos_left _ hn).trans (by omega)
  have he : d ≤ 2*A := p.available.trans (by omega)
  have hd : (d:ℝ) ≤ 2*A := by exact_mod_cast he
  have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ Scale.error R from (p.scale.tiny_pos _).le)
  linarith only [hb,small_error p.scale,hh]

end Shares

end

end SpectralFactors
