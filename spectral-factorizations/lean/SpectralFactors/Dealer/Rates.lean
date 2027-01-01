module

public import SpectralFactors.Dealer.Data

@[expose] public section

/-! Normalizing all weights, including entries equal to zero. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw SpectralFactors.Zero SpectralFactors.Zero.Frame Bits

namespace Dealer.Deck

variable {V I : Type} [Fintype V] [Fintype I] {G H S : Edges V} {e : Finset V}
variable {d R : ℕ} {u N m K : ℝ} {C Q E : I → Edges V} {W : I → Finset V → ℝ} {i j : I}
variable (q : Deck G E W R d)
include q

lemma probability_low (he : e ∈ G) (hi : e ∈ E i) :
    Scale.unit R/(4*rows R) ≤ q.table.p e i := by
  have hh := (q.bounds e he i).1 hi
  rw [q.prob,div_le_div_iff₀ (mul_pos (by norm_num) q.rows_pos) (q.pos he)]
  have he' := mul_le_mul_of_nonneg_left (q.normal_range he).2 q.scale.unit_pos.le
  have hi' := mul_le_mul_of_nonneg_right hh.1 q.rows_pos.le
  linarith only [he',hi']

lemma probability_high (he : e ∈ G) (i : I) :
    q.table.p e i * rows R ≤ 32*(R:ℝ)^2 := by
  rw [q.prob,div_mul_eq_mul_div,div_le_iff₀ (q.pos he)]
  have he' := mul_le_mul_of_nonneg_left (q.normal_range he).1 (sq_nonneg (R:ℝ))
  have hi' := mul_le_mul_of_nonneg_right (q.w_range he i).2 q.rows_pos.le
  linarith only [he',hi']

lemma ratio (he : e ∈ G) (i : I) :
    q.table.p e i * rows R ≤ (1+Scale.unit R)*W i e := by
  have hh := (abs_le.mp (q.normal e he)).1
  change -(precision R*rows R) ≤ total W e - rows R at hh
  have hl := mul_le_mul_of_nonneg_right (prec_tiny q.scale) q.rows_pos.le
  have hu := mul_le_mul_of_nonneg_left (q.normal_range he).1 q.scale.unit_pos.le
  have hs : (rows R:ℝ) ≤ (1+Scale.unit R)*total W e := by linarith only [hh,hl,hu]
  rw [q.prob,div_mul_eq_mul_div,div_le_iff₀ (q.pos he)]
  linarith only [mul_le_mul_of_nonneg_left hs (q.w_range he i).1]

lemma prob_error (he : e ∈ G) (i : I) :
    |q.table.p e i - W i e / rows R| ≤ tiny R 100 / rows R := by
  have hp := q.table.pos e he i
  have hh := q.normal e he
  rw [abs_sub_comm] at hh
  have hv : q.table.p e i * total W e = W i e := by
    rw [q.prob,div_mul_cancel₀ _ (q.pos he).ne']
  have heq : |q.table.p e i - W i e / rows R| * rows R =
      q.table.p e i * |(rows R:ℝ) - total W e| := by
    conv_lhs =>
      rhs
      rw [← abs_of_pos q.rows_pos]
    rw [← abs_mul,sub_mul,div_mul_cancel₀ _ q.rows_pos.ne',← hv,← mul_sub,abs_mul,
      abs_of_nonneg hp]
  rw [le_div_iff₀ q.rows_pos,heq]
  apply (mul_le_mul_of_nonneg_left hh hp).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (q.probability_high he i) (q.scale.tiny_pos 128).le).trans
  have hr := q.scale.pos
  have h₁ : precision R*(32*(R:ℝ)^2) = 32*tiny R 126 := by
    unfold precision tiny
    field_simp
  unfold precision at h₁
  rw [h₁]
  exact q.scale.absorb (by norm_num) (by decide)

lemma probability_sum (hs : S ⊆ G) (i : I) :
    |(∑ e ∈ S, q.table.p e i) - (∑ e ∈ S, W i e) / rows R| ≤
      tiny R 100 * (S.card/rows R:ℝ) := by
  rw [sum_div,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=S) (fun e he => q.prob_error (hs he) i)).trans
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Dealer.Deck

end

end SpectralFactors
