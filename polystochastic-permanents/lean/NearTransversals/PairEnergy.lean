module

public import NearTransversals.FrameBounds

@[expose] public section

/-! The two-place coefficient is the orthogonal residual of a matrix. -/

namespace NearTransversals

open Contour Finset
open scoped BigOperators ComplexConjugate

noncomputable section

variable {n : ℕ} {a : Point n} {w : Array3 n} {lam : ℝ}

def fiber (w : Array3 n) (a : Point n) (i : Fin 3) (p : Cell n) :=
  ∑ x, (NearTransversals.wheel w i x p.1 p.2 : ℂ) * a (i,x)

def pairAxis (a : Point n) (i : Fin 3) (p : Cell n) :=
  conj (a (i+1,p.1)) * conj (a (i+2,p.2))

def pairRem (w : Array3 n) (a : Point n) (lam : ℝ) (i : Fin 3) :=
  fiber w a i - (lam:ℂ) • pairAxis a i

theorem Polystochastic.fiber_sq (hw : Polystochastic w) (a : Point n) (i : Fin 3) (p : Cell n) :
    ‖fiber w a i p‖^2 ≤ ∑ x, NearTransversals.wheel w i x p.1 p.2 * ‖a (i,x)‖^2 := by
  have hh := hw.wheel i
  have hu : ‖fiber w a i p‖ ≤ ∑ x, NearTransversals.wheel w i x p.1 p.2 * ‖a (i,x)‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    exact sum_congr rfl fun x _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hh.nonneg _ _ _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (prob_cauchy _
    (fun x => hh.nonneg x p.1 p.2) (hh.row _ _) (fun x => ‖a (i,x)‖))

theorem Polystochastic.fiber_energy (hw : Polystochastic w) (a : Point n) (i : Fin 3) :
    energy (fiber w a i) ≤ n * ∑ x, ‖a (i,x)‖^2 := by
  have hh := hw.wheel i
  refine (sum_le_sum (s := univ) (fun p _ => hw.fiber_sq a i p)).trans_eq ?_
  rw [Fintype.sum_prod_type]
  have he (y : Fin n) : ∑ z, ∑ x, NearTransversals.wheel w i x y z * ‖a (i,x)‖^2 =
      ∑ x, ‖a (i,x)‖^2 := by
    rw [sum_comm]
    simp only [← sum_mul,hh.symbol,one_mul]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem pairAxis_energy (a : Point n) (i : Fin 3) :
    energy (pairAxis a i) =
      (∑ y, ‖a (i+1,y)‖^2) * ∑ z, ‖a (i+2,z)‖^2 := by
  simp only [energy,Fintype.sum_prod_type,pairAxis,norm_mul,Complex.norm_conj,mul_pow,
    ← mul_sum, ← sum_mul]

theorem pairAxis_fiber (w : Array3 n) (a : Point n) (i : Fin 3) :
    herm (pairAxis a i) (fiber w a i) = ∑ x, a (i,x) * contract w a i x := by
  rw [herm,Fintype.sum_prod_type]
  simp only [pairAxis,fiber,map_mul,starRingEnd_self_apply,mul_sum,contract]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext y
    rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Frame.pair_orth (h : Frame w a lam) (i : Fin 3) :
    herm (pairAxis a i) (pairRem w a lam i) = 0 := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast h.size.ne'
  have he := h.cubic_eq
  rw [cubic_coord w a i,div_eq_iff (pow_ne_zero _ hn)] at he
  rw [pairRem,herm_sub,pairAxis_fiber,he,herm_right,herm_self,pairAxis_energy,h.square,h.square,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

theorem Frame.pair_energy (h : Frame w a lam) (hw : Polystochastic w) (i : Fin 3) :
    energy (pairRem w a lam i) ≤ (1-lam^2) * (n:ℝ)^2 := by
  have hh := hw.fiber_energy a i
  rw [h.square] at hh
  have he := energy_orth_scaled (h.pair_orth i) (lam:ℂ) 1
  rw [one_smul, pairRem, add_sub_cancel, pairAxis_energy,h.square,h.square,norm_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  unfold pairRem
  linarith

end

end NearTransversals
