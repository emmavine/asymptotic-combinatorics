module

public import NearTransversals.ScaledStationary

@[expose] public section

/-! A coordinate cap and the mean amplitude defect, including zero coordinates. -/

namespace NearTransversals

open Finset Reveal
open scoped BigOperators ComplexConjugate

noncomputable section

variable {n : ℕ} {a : Point n} {w : Array3 n} {lam : ℝ}

theorem Polystochastic.two_squares (h : Polystochastic w) (x : Fin n)
    (b c : Fin n → ℂ) :
    ∑ y, ∑ z, w x y z * (‖b y‖^2 + ‖c z‖^2) =
      (∑ y, ‖b y‖^2) + ∑ z, ‖c z‖^2 := by
  simp only [mul_add,sum_add_distrib]
  congr 1
  · simp only [← sum_mul,h.symbol,one_mul]
  · rw [sum_comm]
    simp only [← sum_mul,h.column,one_mul]

theorem Frame.contract_bound (h : Frame w a lam) (hw : Polystochastic w)
    (i : Fin 3) (x : Fin n) : ‖contract w a i x‖ ≤ n := by
  have hh := hw.wheel i
  have he := hh.two_squares x (fun y => a (i+1,y)) (fun z => a (i+2,z))
  rw [h.square,h.square] at he
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2),two_mul (n:ℝ),← he,contract]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hh.nonneg _ _ _),
    mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖a (i+1,y)‖ - ‖a (i+2,z)‖)])
    (hh.nonneg _ _ _)

theorem Frame.coordinate (h : Frame w a lam) (hw : Polystochastic w) (p : Coord n) :
    lam * ‖a p‖ ≤ 1 := by
  obtain ⟨i,x⟩ := p
  have he := h.contract_bound hw i x
  have hn : (0:ℝ) < n := by exact_mod_cast h.size
  rw [h.coord,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg h.pos.le,Complex.norm_conj,mul_assoc] at he
  exact (mul_le_mul_iff_right₀ hn).mp (by rwa [mul_one])

theorem Frame.amplitude (h : Frame w a lam) (hw : Polystochastic w)
    (hl : 3/4 ≤ lam) (i : Fin 3) : Words.Amplitude (Reveal.slice a i) where
  unit := by simp only [Reveal.slice,h.square,Fintype.card_fin]
  bounded x := by
    change ‖a (i,x)‖ ≤ 2
    nlinarith [h.coordinate hw (i,x),norm_nonneg (a (i,x))]

theorem Frame.sq_le (h : Frame w a lam) (hw : Polystochastic w)
    (hl : 3/4 ≤ lam) (p : Coord n) : ‖a p‖^2 ≤ 1 + 4*(1-lam) := by
  have he := pow_le_pow_left₀ (mul_nonneg h.pos.le (norm_nonneg _)) (h.coordinate hw p) 2
  rw [mul_pow,one_pow] at he
  have hp : 1/2 ≤ lam^2 := by nlinarith
  refine (mul_le_mul_iff_right₀ (pow_pos h.pos 2)).mp (he.trans ?_)
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hp),sq_nonneg (1-lam)]

theorem Frame.defect_sum (h : Frame w a lam) (hw : Polystochastic w)
    (hl : 3/4 ≤ lam) (i : Fin 3) :
    ∑ x, defects a (i,x) ≤ 8*n*(1-lam) := by
  have he (x : Fin n) : defects a (i,x) ≤ (8*(1-lam)+1) - ‖a (i,x)‖^2 := by
    rw [defects,Words.defect,abs_le]
    constructor <;> linarith [h.le,h.sq_le hw hl (i,x)]
  refine (sum_le_sum (s := univ) (fun x _ => he x)).trans_eq ?_
  rw [sum_sub_distrib,h.square,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem Frame.defect (h : Frame w a lam) (hw : Polystochastic w)
    (hl : 3/4 ≤ lam) : Defect n (1-lam) (defects a) where
  alphabet := by simp [Coord]
  nonneg _ := abs_nonneg _
  bounded p := Words.defect_le ((h.amplitude hw hl p.1).bounded p.2)
  total := by
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun i _ => h.defect_sum hw hl i).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring

end

end NearTransversals
