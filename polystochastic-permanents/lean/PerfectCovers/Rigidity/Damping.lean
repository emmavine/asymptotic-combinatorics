module

public import PerfectCovers.Rigidity.Factors

@[expose] public section

/-! The exponent available from the full stars and the independent trials. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

def starGap (L : Square n) (a μ : Coord n → G) (E : Finset (Coord n))
    (χ : AddChar G ℂ) : ℝ :=
  ∑ v ∈ E, ∑ p ∈ cells L v, gap χ (defect L a p - μ v)

def cellGap (L : Square n) (a : Coord n → G) (E : Finset (Coord n))
    (χ : AddChar G ℂ) : ℝ :=
  ∑ p ∈ ordinary L E, gap χ (defect L a p)

theorem term_norm (d : Data L a E C δ) (u : Majorities L a E δ μ)
    (χ : AddChar G ℂ) : ‖term L a E χ‖ ≤
      Real.exp (-(((99/100)*cellGap L a E χ + (1/2)*starGap L a μ E χ)/n)) := by
  rw [term,norm_mul,norm_mul,Complex.norm_conj,χ.norm_apply,one_mul,norm_prod,norm_prod]
  have hs := prod_le_prod₀ (s := E) (fun v _ => norm_nonneg _)
    (fun v hv => star_norm d u χ v hv)
  have hc := prod_le_prod₀ (s := ordinary L E) (fun p _ => norm_nonneg _)
    (fun p _ => ordinary_norm (L := L) d.large a p χ)
  refine (mul_le_mul hs hc (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add]
  congr 1
  simp only [← sum_div,sum_neg_distrib,← mul_sum,cellGap,starGap]
  ring

end

end PerfectCovers.Rigidity
