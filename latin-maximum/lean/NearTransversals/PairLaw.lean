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

theorem Frame.fiber_le (h : Frame w a lam) (hw : Polystochastic w)
    (hl : 3/4 ≤ lam) (i : Fin 3) (p : Cell n) : ‖fiber w a i p‖ ≤ 2 := by
  have hh := hw.wheel i
  refine (norm_sum_le _ _).trans ?_
  have he (x : Fin n) : ‖(wheel w i x p.1 p.2 : ℂ) * a (i,x)‖ ≤
      wheel w i x p.1 p.2 * 2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hh.nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left ((h.amplitude hw hl i).bounded x) (hh.nonneg _ _ _)
  refine (sum_le_sum (fun x _ => he x)).trans_eq ?_
  rw [← sum_mul,hh.row,one_mul]

theorem Frame.pair_le (h : Frame w a lam) (hw : Polystochastic w)
    (hl : 3/4 ≤ lam) (i : Fin 3) (p : Cell n) : ‖pairRem w a lam i p‖ ≤ 6 := by
  rw [pairRem,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.pos.le,pairAxis,
    norm_mul,Complex.norm_conj,Complex.norm_conj]
  have hh : ∀ i x, ‖a (i,x)‖ ≤ 2 := fun i x => (h.amplitude hw hl i).bounded x
  refine (add_le_add (h.fiber_le hw hl i p) (mul_le_mul h.le
    (mul_le_mul (hh (i+1) p.1) (hh (i+2) p.2) (norm_nonneg _) (by norm_num))
      (by positivity) zero_le_one)).trans_eq ?_
  norm_num

theorem Frame.pair_lines (h : Frame w a lam) (hw : Polystochastic w)
    (hl : 3/4 ≤ lam) (i : Fin 3) : LineLaw (fun v => ‖pairCoeff w a lam i v‖) := by
  refine LineLaw.of_uniform h.size (fun _ => norm_nonneg _) (fun v => ?_)
  rw [pairCoeff_norm]
  exact div_le_div_of_nonneg_right (h.pair_le hw hl _ _) (by positivity)

theorem pair_sum (hn : 0 < n) (w : Array3 n) (a : Point n) (lam : ℝ) (i : Fin 3) :
    ∑ v, ‖pairCoeff w a lam i v‖ = (∑ p, ‖pairRem w a lam i p‖) / (n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [box_sum_last i,Fintype.sum_prod_type]
  simp only [pairCoeff_norm,put_second,put_third,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum, ← sum_div]
  field_simp

theorem Frame.pair_sum_sq (h : Frame w a lam) (hw : Polystochastic w) (i : Fin 3) :
    (∑ v, ‖pairCoeff w a lam i v‖)^2 ≤ 2*(1-lam) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.size
  rw [pair_sum h.size, div_pow,div_le_iff₀ (by positivity)]
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ : Cell n => (1:ℝ))
    (fun p => ‖pairRem w a lam i p‖)
  simp only [one_mul,one_pow,sum_const,card_univ,Cell,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (h.pair_energy hw i) (by positivity)).trans ?_)
  nlinarith only [mul_nonneg (sq_nonneg (1-lam)) (sq_nonneg ((n:ℝ)^2))]

theorem Frame.pair_mass (h : Frame w a lam) (hw : Polystochastic w)
    (hr : Reserve n N β R (1-lam)) (i : Fin 3) :
    ∑ v, ‖pairCoeff w a lam i v‖ ≤ 1/R := by
  rw [le_div_iff₀ hr.rpos,mul_comm,← sq_le_sq₀
    (mul_nonneg hr.rpos.le (sum_nonneg (fun _ _ => norm_nonneg _))) zero_le_one,
    mul_pow,one_pow]
  exact (mul_le_mul_of_nonneg_left (h.pair_sum_sq hw i) (sq_nonneg _)).trans hr.pair

end

end NearTransversals
