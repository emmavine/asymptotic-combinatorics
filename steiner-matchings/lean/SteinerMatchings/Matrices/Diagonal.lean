module

public import SteinerMatchings.Matrices.Pointwise

@[expose] public section

/-! The entries on the diagonal and the constant direction. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions

namespace Matrices

variable {r n : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)} {t : ℝ}

theorem iid_form (r : ℕ) (v : Vec (Fin n)) :
    Laws.form (fun _ : Word r n => 1) v = Laws.linear v ^ r := by
  rw [Laws.form,evaluate,Laws.linear,← sum_div,div_pow]
  have hu : (∑ i, v i)^r = ∑ y : Word r n, ∏ j, v (y j) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (Fintype.prod_sum (fun (_ : Fin r) i => v i))
  rw [hu,sum_div]
  refine sum_congr rfl fun y _ => ?_
  simp only [coefficient,Complex.ofReal_one,Complex.ofReal_pow,one_div,div_eq_mul_inv,one_mul,mul_comm]

theorem raw_repeat (hc : Exposure.Repetition w) (hn : 0 < n) (hr : 0 < r)
    (hz : Laws.linear v = 0) (i : Fin n) : raw w v i i = 0 := by
  have he : (fun y : Word r n => w (cons i (cons i y))) = fun _ => 1 := by
    funext y
    refine hc _ fun hinj => ?_
    have hj : cons i (cons i y) (Fin.succ 0) = cons i (cons i y) 0 := by simp only [cons_zero,cons_succ]
    exact Fin.succ_ne_zero _ (hinj hj)
  have hh := raw_as_form hn w v i i
  rw [he,iid_form,hz,zero_pow hr.ne'] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hn.ne')

theorem repeated_entry (hc : Exposure.Repetition w) (hn : 0 < n) (hr : 0 < r)
    (hz : Laws.linear v = 0) (i : Fin n) :
    (n:ℂ) * reduced w v i i =
      -(value w v : ℂ) * conj (Directions.scaled v i)^2 := by
  rw [reduced,raw_repeat hc hn hr hz i,zero_sub,mul_neg,mul_left_comm,axis_scaled]
  ring

theorem center_reduced (hw : Balanced w) (hn : 0 < n) (hr : 2 ≤ r) (i j : Fin n) :
    reduced w (Laws.center n) i j = 0 := by
  have he := raw_as_form hn w (Laws.center n) i j
  rw [center_eval ((hw.tail i).tail j) hn hr] at he
  have hv : value w (Laws.center n) = 1 := by
    rw [value,center_eval hw hn (by omega),Complex.one_re]
  have hu (x : Fin n) : Directions.scaled (Laws.center n) x = 1 := by
    unfold Directions.scaled Laws.center
    rw [one_div,mul_inv_cancel₀ (root_ne hn)]
  apply (mul_left_cancel₀ (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne'))
  rw [reduced,mul_sub,he,hv,Complex.ofReal_one,one_mul,axis_scaled,hu,hu]
  simp

end Matrices

end

end SteinerMatchings
