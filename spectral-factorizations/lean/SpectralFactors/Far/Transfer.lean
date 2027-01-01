module

public import SpectralFactors.Far.Skeleton
public import SpectralFactors.Far.Powers

@[expose] public section

/-! Five terms account for the logarithmic loss. -/

namespace SpectralFactors.Far

open Finset Real
open scoped Classical

noncomputable section

variable {d D s : ℕ} {x v : ℝ}

lemma logarithm (b : Scale d x v) : log ((d:ℝ)+1) ≤ x := by
  have hh : 100*log ((d:ℝ)+1) ≤ x := b.clock
  linarith only [hh,b.pos]

lemma reserve_loss (b : Scale d x v) (q : Plan d D s x v) :
    (s:ℝ)*(log d-2) ≤ d/x ∧ (s:ℝ) ≤ d/x := by
  have hd : (0:ℝ) < d := by exact_mod_cast b.d_pos
  have hh : (s:ℝ)*x ≤ d/x := by
    rw [le_div_iff₀ b.pos, mul_assoc,← pow_two]
    exact q.upper
  have hlog := (Real.log_le_log hd (Budget.le_base d)).trans (logarithm b)
  constructor
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hlog] : log d-2 ≤ x)
      (Nat.cast_nonneg _)).trans hh
  exact (le_mul_of_one_le_right (Nat.cast_nonneg s) b.one).trans hh

lemma ratio_loss (b : Scale d x v) (q : Plan d D s x v) :
    (D:ℝ)*(log d-log D) ≤ d/x := by
  have hd : (0:ℝ) < d := by exact_mod_cast b.d_pos
  have hD : (0:ℝ) < D := by
    exact_mod_cast (show 0 < D by have := q.half; have := b.d_pos; omega)
  have he : (D:ℝ)+s=d := by exact_mod_cast q.split
  rw [← Real.log_div hd.ne' hD.ne']
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < (d:ℝ)/D by positivity)) hD.le).trans
  rw [mul_sub,mul_div_cancel₀ _ hD.ne',mul_one]
  linarith only [he,(reserve_loss b q).2]

lemma partial_loss (b : Scale d x v) (q : Plan d D s x v) : (D:ℝ)*v ≤ d/x := by
  have hx := b.pos
  have hs : (D:ℝ) ≤ d := by exact_mod_cast (show D ≤ d by have := q.split; omega)
  have hv : v ≤ 1/x := b.defect.trans
    (one_div_le_one_div_of_le hx (le_self_pow₀ b.one (by decide)))
  calc
    _ ≤ D*(1/x) := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg D)
    _ ≤ (d:ℝ)*(1/x) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

lemma encoding_loss (b : Scale d x v) :
    (d:ℝ)*(1/((d:ℝ)+1) + 16*(1/x^500)*log ((d:ℝ)+1)) ≤ 2*(d/x) := by
  have hx := b.pos
  have h₁ : (d:ℝ)/((d:ℝ)+1) ≤ d/x := div_le_div_of_nonneg_left (Nat.cast_nonneg d)
    hx (by linarith only [b.x_le_d])
  have hw := b.step (by norm_num : (16:ℝ) ≤ 100000) (by decide : 2 < 500)
  have h₂ : 16*(1/x^500)*log ((d:ℝ)+1) ≤ 1/x := by
    apply (mul_le_mul_of_nonneg_left (logarithm b) (show 0 ≤ 16*(1/x^500) by positivity)).trans
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hx]
    linarith only [hw]
  rw [mul_add,mul_one_div,two_mul]
  exact add_le_add h₁ ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg d)).trans_eq (by ring))

lemma total_loss (b : Scale d x v) (q : Plan d D s x v) :
    (d:ℝ)*(log d-2-5*(1/x)) ≤ D*(log D-2-v) -
      d*(1/((d:ℝ)+1) + 16*(1/x^500)*log ((d:ℝ)+1)) := by
  have he : (D:ℝ)+s=d := by exact_mod_cast q.split
  have hh := congrArg (fun z : ℝ => z*(log d-2)) he
  calc
    _ = d*(log d-2)-5*(d/x) := by ring
    _ ≤ _ := by
      linarith only [hh,(reserve_loss b q).1,ratio_loss b q,partial_loss b q,encoding_loss b]

theorem transfer : Transfer := by
  intro d D s n k x v b q hn he
  have hd := b.d_pos
  have hk : (0:ℝ) < k := by
    by_contra! h
    exact (not_lt.mpr h) (pos_of_mul_pos_left (lt_of_lt_of_le (Real.exp_pos _) he)
      (Real.exp_pos _).le)
  have hh := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_mul hk.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp] at hh
  rw [le_div_iff₀ (by positivity)]
  have ht := mul_le_mul_of_nonneg_left (total_loss b q) (Nat.cast_nonneg n)
  linarith only [hh,ht]
end

end SpectralFactors.Far
