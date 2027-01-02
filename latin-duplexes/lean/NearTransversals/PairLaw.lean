module

public import NearTransversals.PairEnergy
public import NearTransversals.TaggedLaw

@[expose] public section

/-! Small total variation of a row with exactly two active places. -/

namespace NearTransversals

open Contour Finset Reveal
open scoped BigOperators ComplexConjugate Classical

noncomputable section

variable {n N : ℕ} {a : Point n} {w : Array3 n} {lam R β : ℝ}

def pairCoeff (w : Array3 n) (a : Point n) (lam : ℝ) (i : Fin 3) (v : Box n) :=
  pairRem w a lam i (v (i+1),v (i+2)) / (n:ℂ)^3

theorem pairCoeff_norm (w : Array3 n) (a : Point n) (lam : ℝ) (i : Fin 3) (v : Box n) :
    ‖pairCoeff w a lam i v‖ = ‖pairRem w a lam i (v (i+1),v (i+2))‖ / (n:ℝ)^3 := by
  rw [pairCoeff,norm_div,norm_pow,Complex.norm_natCast]

theorem pair_sum (hn : 0 < n) (w : Array3 n) (a : Point n) (lam : ℝ) (i : Fin 3) :
    ∑ v, ‖pairCoeff w a lam i v‖ = (∑ p, ‖pairRem w a lam i p‖) / (n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [box_sum_last i,Fintype.sum_prod_type]
  simp only [pairCoeff_norm,put_second,put_third,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum, ← sum_div]
  field_simp

end

end NearTransversals
