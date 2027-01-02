module

public import NearTransversals.ScaledStationary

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

end

end NearTransversals
