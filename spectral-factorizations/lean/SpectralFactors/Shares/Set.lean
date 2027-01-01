module

public import SpectralFactors.Scale.Variance

@[expose] public section

/-! Rounding the ordinary degree and assigning the remaining colors. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real Budget Scale

namespace Shares

variable {R d r r₀ A B a m k : ℕ} {c : ℝ}

/-- Equal ordinary degrees and one designated remainder. -/
structure Plan (R d r r₀ : ℕ) (c : ℝ) : Prop where
  scale : Large R d
  total : r₀ + rows R*r = d
  fraction : (r₀ : ℝ) = c*d
  low : Scale.unit R ≤ c
  high : c ≤ 2*Scale.unit R

lemma available (z : Large R d) : (rows R : ℝ) ≤ Scale.unit R*d := by
  rw [Scale.unit,one_div,inv_mul_eq_div,le_div_iff₀ z.pos,rows_cast,← pow_succ]
  exact z.degree (by decide)

theorem plan (z : Large R d) : ∃ r r₀ c, Plan R d r r₀ c := by
  let L := rows R
  let u := Scale.unit R
  let r := ⌊(1-u)*per R d⌋₊
  have hp := z.dpos
  have hl : (0:ℝ) < L := by exact_mod_cast z.rows_pos
  have hu : 0 < u := z.unit_pos
  have hu' : u ≤ 1 := z.unit_le.trans (by norm_num)
  have he : (1-u)*per R d * L = (1-u)*d := by rw [mul_assoc,z.per_mul]
  have h₁ : (r:ℝ)*L ≤ (1-u)*d :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hu')
      z.per_pos.le)) hl.le).trans_eq he
  have h₂ : (1-u)*d < ((r:ℝ)+1)*L :=
    he.symm.trans_lt (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hl)
  have h₃ : L*r ≤ d := by
    have hh : (L:ℝ)*r ≤ d := by linarith only [h₁,mul_pos hu hp]
    exact_mod_cast hh
  let t := d - L*r
  have ht : t + L*r = d := Nat.sub_add_cancel h₃
  have hc : (t:ℝ) + (L:ℝ)*r = d := by exact_mod_cast ht
  refine ⟨r,t,t/(d:ℝ),z,ht,(div_mul_cancel₀ _ hp.ne').symm,?_,?_⟩
  · rw [le_div_iff₀ hp]
    change u*_ ≤ _
    linarith only [hc,h₁]
  · rw [div_le_iff₀ hp]
    have hb : (L:ℝ) ≤ u*d := available z
    change _ ≤ 2*u*_
    linarith only [hc,h₂,hb]

def allot (I : Type) (r r₀ : ℕ) (i : Option I) : ℕ :=
  match i with
  | none => r₀
  | some _ => r

lemma Plan.sum {I : Type} [Fintype I] (p : Plan R d r r₀ c)
    (hi : Fintype.card I = rows R) : ∑ i, allot I r r₀ i = d := by
  simpa [Fintype.sum_option,allot,hi] using p.total

end Shares

end

end SpectralFactors
