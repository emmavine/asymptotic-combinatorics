module

public import SteinerMatchings.Rows.Wide

@[expose] public section

/-! Single active letters at a direction of zero mean. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices

namespace Rows

variable {d n r : ℕ} {v z : Vec (Fin n)}

structure Row (d n : ℕ) where
  mask : Finset (Fin d)
  coeff : Word d n → ℂ
  nonempty : mask.Nonempty

def Row.term (R : Row d n) (v z : Vec (Fin n)) :=
  Matrices.polynomial R.coeff R.mask v z

def Row.positive (R : Row d n) (x : Word d n) := ‖R.coeff x‖

def free (r n : ℕ) : Row (r+2) n where
  mask := {0}
  coeff _ := 1/(n:ℂ)^(r+2)
  nonempty := singleton_nonempty _

@[simp] theorem free_card (r n : ℕ) : (free r n).mask.card = 1 := card_singleton _

theorem free_measure {w : Table (r+2) n} (h : Matrices.Data w v) (N : ℕ) (H a : ℝ) :
    Exposure.Measure w N H a (free r n).mask (free r n).positive where
  nonneg _ := norm_nonneg _
  upper x := by
    have hn := h.order
    simp only [Row.positive,free,norm_div,norm_one,norm_pow,Complex.norm_natCast,
      div_mul_cancel₀ _ (show (n:ℝ)^(r+2) ≠ 0 by positivity)]
    exact one_le_mul_of_one_le_of_one_le (Exposure.bound_one _)
      (le_add_of_nonneg_left (h.bal.nonneg x))
  small he := by simp at he
  gain _ _ he := by simp at he

theorem free_eval (r : ℕ) (hn : 0 < n) (hz : Laws.linear v = 0) (z : Vec (Fin n)) :
    (free r n).term v z = Laws.linear z := by
  have he : ∑ i, Sectors.across v z i = ∑ i, z i := by
    have hh : ∑ i, v i = 0 := by
      rw [Laws.linear,← sum_div,div_eq_zero_iff] at hz
      exact hz.resolve_right (Laws.root_ne hn)
    simp only [Sectors.across_apply,sum_sub_distrib,← sum_mul,hh,zero_mul,sub_zero]
  rw [Row.term,Matrices.polynomial,Laws.sum_cons,Laws.linear,← sum_div,← he,sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [free,prod_singleton,cons_zero,Sectors.cross,sum_const,card_univ,card_word,
    nsmul_eq_mul,Nat.cast_pow]
  have hr := Laws.root_ne hn
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [pow_succ (n:ℂ) (r+1)]
  field_simp
  rw [Laws.root_sq]

end Rows

end

end SteinerMatchings
