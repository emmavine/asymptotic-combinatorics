module

public import SteinerMatchings.Matrices.Energy

@[expose] public section

/-! Pointwise bounds for the matrix and the scaled form. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions

namespace Matrices

variable {r n : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)} {t : ℝ}

theorem scaled_eval {d : ℕ} (hn : 0 < n) (w : Table d n) (z : Fin d → Vec (Fin n)) :
    evaluate w z = ∑ x, (density w x:ℂ) * ∏ j, Directions.scaled (z j) (x j) := by
  refine sum_congr rfl fun x _ => ?_
  simp only [Directions.scaled,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Laws.density,coefficient,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [← root_sq n,← pow_mul,Nat.mul_comm 2 d,pow_mul]
  have hs := root_ne hn
  field_simp

theorem bounded_form {r : ℕ} {u : Table r n} (hu : Balanced u) (hn : 0 < n) (hr : 0 < r)
    (ha : ∀ i, amplitude v i ≤ 2) : ‖Laws.form u v‖ ≤ 2^r := by
  rw [Laws.form,scaled_eval hn]
  refine (norm_sum_le _ _).trans ?_
  have he (x : Word r n) : 0 ≤ density u x := div_nonneg (hu.nonneg _) (by positivity)
  have ht : (2:ℝ)^r = ∏ _j : Fin r, (2:ℝ) := by simp
  refine le_trans (b := ∑ x, density u x * 2^r) ?_ (by rw [← sum_mul,hu.total hr hn,one_mul])
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (he _),norm_prod,ht]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => ha _)) (he x)

theorem raw_as_form (hn : 0 < n) (w : Table (r+2) n) (v : Vec (Fin n)) (i j : Fin n) :
    (n:ℂ)*raw w v i j = Laws.form (fun y : Word r n => w (cons i (cons j y))) v := by
  rw [raw,Laws.form,evaluate,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [pieces,coefficient,copies,Laws.lift,Complex.ofReal_pow]
  rw [pow_add,root_sq n]
  have hs := root_ne hn
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem raw_bound (hw : Balanced w) (hn : 0 < n) (hr : 0 < r)
    (ha : ∀ i, amplitude v i ≤ 2) (i j : Fin n) :
    n*‖raw w v i j‖ ≤ (2:ℝ)^r := by
  have hh := bounded_form ((hw.tail i).tail j) hn hr ha
  rw [← raw_as_form hn,norm_mul,Complex.norm_natCast] at hh
  exact hh

theorem axis_scaled (v : Vec (Fin n)) (i j : Fin n) :
    (n:ℂ)*axis v (i,j) =
    conj (Directions.scaled v i) * conj (Directions.scaled v j) := by
  simp only [axis,Directions.scaled,map_mul,Complex.conj_ofReal]
  rw [← root_sq n]
  ring

theorem reduced_bound (hw : Balanced w) (hn : 0 < n) (hr : 2 ≤ r)
    (hv : Peak w t v) (hp : 0 ≤ value w v) (ha : ∀ i, amplitude v i ≤ 2) (i j : Fin n) :
    n*‖reduced w v i j‖ ≤ (2:ℝ)^(r+2) := by
  have he : n*‖(value w v:ℂ) * axis v (i,j)‖ ≤ 4 := by
    rw [← Complex.norm_natCast,← norm_mul,mul_left_comm,axis_scaled,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hp,norm_mul,Complex.norm_conj,Complex.norm_conj]
    have hu := mul_le_mul_of_nonneg_right (Saturation.peak_value (by omega) hn hw hv)
      (mul_nonneg (norm_nonneg (Directions.scaled v i)) (norm_nonneg (Directions.scaled v j)))
    have hh := mul_le_mul (ha i) (ha j) (Saturation.amplitude_nonneg _ _) (by norm_num)
    exact hu.trans (by rw [one_mul]; exact hh.trans (by norm_num))
  have hl := raw_bound hw hn (by omega) ha i j
  have ht := mul_le_mul_of_nonneg_left (norm_sub_le (raw w v i j) ((value w v:ℂ)*axis v (i,j)))
    (Nat.cast_nonneg (α := ℝ) n)
  have hc : (4:ℝ) ≤ 2^r := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hr
  rw [pow_add,reduced]
  linarith

end Matrices

end

end SteinerMatchings
