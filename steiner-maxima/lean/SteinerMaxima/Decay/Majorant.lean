module

public import SteinerMaxima.Decay.Amplitude
public import SteinerMaxima.Spectrum.Sector

@[expose] public section

/-! A common summable majorant, uniform over the deletion set. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Rank

namespace Decay

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ α : ℝ} {d m k j i l : ℕ} {H : Site n}

lemma outside (u : Phase n) (t : Table n) (τ : ℝ) (H : Site n) (k : ℕ) (hj : l < 2*j) :
    Spectrum.term u t τ H k l j = 0 := by
  have hw : X u t (Spectrum.test n (n-H.card) l) j 0 = 0 := by
    refine X_vanish u t (fun i hi _ => ?_)
    exact if_neg (by omega)
  rw [Spectrum.term,hw]
  simp

lemma past (u : Phase n) (t : Table n) (τ : ℝ) (H : Site n) (l : ℕ) (hj : k < j) :
    Spectrum.term u t τ H k l j = 0 := by
  simp [Spectrum.term,Nat.descFactorial_eq_zero_iff_lt.mpr hj]

theorem Range.reading (p : Range n d k H.card α τ) (h : Regular u t τ)
    (hj : 2*j ≤ ⌊α*n⌋₊) :
    ‖X u t (Spectrum.test n (n-H.card) ⌊α*n⌋₊) j 0 H ∅‖ ≤
      2^8 * level (funds n j τ) j (16^j) := by
  have hb := p.money hj
  refine ((recurrence h.centered _).term h.control hb (by positivity : 0 ≤ (16:ℝ)^j)
    ?_ (fun _ _ hi => p.test (by omega))).trans ?_
  · rw [card_empty,add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,funds]
    gcongr
    exact_mod_cast p.cut
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) p.cut)
      (level_nonneg hb.nonneg (by positivity) _)

theorem Range.bound (p : Range n d k H.card α τ) (h : Regular u t τ) (j : ℕ) :
    ‖Spectrum.term u t τ H k ⌊α*n⌋₊ j‖ ≤ big * (1/2)^j * Real.exp (-(n:ℝ)*τ/16) := by
  have := big_pos
  by_cases hj : 2*j ≤ ⌊α*n⌋₊
  · rw [Spectrum.term,norm_mul,norm_mul]
    refine le_trans ?_ (p.combine hj)
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _)
      (normalized p.posn p.le j)).trans (power p.pos p.height _)) (p.reading h hj)
      (norm_nonneg _) (Real.exp_pos _).le
  · rw [outside u t τ H k (lt_of_not_ge hj),norm_zero]
    positivity

end Decay

end

end SteinerMaxima
