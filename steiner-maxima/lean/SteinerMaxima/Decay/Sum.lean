module

public import SteinerMaxima.Decay.Majorant

@[expose] public section

/-! Uniform decay of the complete sector and of its principal factor. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Rank

namespace Decay

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ α : ℝ} {d m k j i l : ℕ} {H : Site n}

def total (u : Phase n) (t : Table n) (τ : ℝ) (H : Site n) (k l : ℕ) :=
  ∑ j ∈ range (k+1), Spectrum.term u t τ H k l j

def scale (u : Phase n) (τ : ℝ) (H : Site n) (k : ℕ) :=
  ((1-τ:ℝ):ℂ)^k * free u H

theorem finite (u : Phase n) (t : Table n) (τ : ℝ) (H : Site n) (k l : ℕ) :
    HasSum (Spectrum.term u t τ H k l) (total u t τ H k l) := by
  refine hasSum_sum_of_ne_finset_zero (s:=range (k+1)) (fun j hj => ?_)
  rw [mem_range] at hj
  exact past u t τ H l (by omega)

lemma geom : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

theorem Range.total_bound (p : Range n d k H.card α τ) (h : Regular u t τ) :
    ‖total u t τ H k ⌊α*n⌋₊‖ ≤ 2*big*Real.exp (-(n:ℝ)*τ/16) := by
  refine le_trans (norm_sum_le _ _) ?_
  refine (sum_le_sum (s:=range (k+1)) (fun j _ => p.bound h j)).trans ?_
  rw [← sum_mul,← mul_sum,mul_comm (2:ℝ) big]
  have hs : ∑ j ∈ range (k+1), (1/2:ℝ)^j ≤ 2 :=
    (geom.summable.sum_le_tsum (range (k+1)) (fun j _ => by positivity)).trans_eq geom.tsum_eq
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs big_pos.le) (Real.exp_pos _).le

theorem Range.scale_bound (p : Range n d k H.card α τ) (h : Regular u t τ) :
    ‖scale u τ H k‖ ≤ 2^8*Real.exp (-(n:ℝ)*τ/16) := by
  have hc : (n:ℝ)/10 ≤ (k:ℝ) := by simpa using p.slack (j:=0) (by simp)
  have he := mul_le_mul_of_nonneg_right hc p.pos
  rw [scale,norm_mul,mul_comm]
  exact mul_le_mul ((norm_free_two h.control.unit H).trans
    (pow_le_pow_right₀ (by norm_num) p.cut))
    ((power p.pos p.height k).trans (Real.exp_le_exp.mpr
      (by linarith only [he,mul_nonneg p.posn.le p.pos]))) (norm_nonneg _) (by positivity)

lemma damped {a : ℝ} (ha : 0 ≤ a) : Real.exp (-a/16) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

lemma Range.damp {a : ℕ} (p : Range n d k a α τ) : Real.exp (-(n:ℝ)*τ/16) ≤ 1 := by
  rw [neg_mul]
  exact damped (mul_nonneg p.posn.le p.pos)

end Decay

end

end SteinerMaxima
