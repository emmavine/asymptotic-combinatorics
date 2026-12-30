module

public import SteinerMaxima.Kernels.Centering

@[expose] public section

/-! The quadratic remainder is orthogonal to the axial product. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

theorem orthogonal_sum (f g : Phase n) (ho : ∑ i, f i * conj (g i) = 0) :
    ∑ i, ‖f i + g i‖^2 = (∑ i, ‖f i‖^2) + ∑ i, ‖g i‖^2 := by
  have hh : ∑ i, g i * conj (f i) = 0 := by
    have := congrArg (starRingEnd ℂ) ho
    simpa only [map_sum,map_mul,starRingEnd_self_apply,map_zero,mul_comm (conj (f _))] using this
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_add,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    map_add,add_mul,mul_add,sum_add_distrib,ho,hh,add_zero,zero_add]

theorem residue_orthogonal (h : Point u a) (hb : Pair u a B) (x : Fin n) :
    ∑ y, residue2 (axis u) a B x y * conj ((a:ℂ)*plane (axis u) x y) = 0 := by
  have hz : ∑ y, residue2 (axis u) a B x y * u y = 0 := by
    simpa only [T1,smul_eq_mul] using zero_two h hb x
  have he (y) : residue2 (axis u) a B x y * conj ((a:ℂ)*plane (axis u) x y) =
      ((a:ℂ)*u x) * (residue2 (axis u) a B x y * u y) := by
    simp only [plane,axis,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  simp only [he,← mul_sum,hz,mul_zero]

theorem residue_energy (h : Point u a) (hb : Pair u a B) :
    (∑ x, ∑ y, ‖residue2 (axis u) a B x y‖^2) + (n:ℝ)^2*a^2 =
      ∑ x, ∑ y, ‖B x y‖^2 := by
  have he (x : Fin n) : ∑ y, ‖B x y‖^2 =
      (∑ y, ‖residue2 (axis u) a B x y‖^2) + a^2*‖u x‖^2*n := by
    have hx := orthogonal_sum (residue2 (axis u) a B x)
      (fun y => (a:ℂ)*plane (axis u) x y) (residue_orthogonal h hb x)
    have hh (y) : residue2 (axis u) a B x y + (a:ℂ)*plane (axis u) x y = B x y :=
      sub_add_cancel _ _
    have hs (y) : ‖(a:ℂ)*plane (axis u) x y‖^2 = a^2*‖u x‖^2*‖u y‖^2 := by
      simp only [plane,axis,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
        Complex.norm_conj,sq_abs]
      ring
    simpa only [hh,hs,← mul_sum,h.unit] using hx
  rw [sum_congr rfl (fun x _ => he x),sum_add_distrib,← sum_mul,← mul_sum,h.unit]
  ring

theorem pair_mean (h : Point u a) (hb : Pair u a B) :
    ∑ x, ∑ y, ‖residue2 (axis u) a B x y‖ ≤ 2*(n:ℝ)^2*√(1-a) := by
  have hτ : 0 ≤ 1-a := sub_nonneg.mpr h.low
  have hh : ∑ x, ∑ y, ‖residue2 (axis u) a B x y‖^2 ≤ 4*(n:ℝ)^2*(1-a) := by
    have hz : 1-a^2 ≤ 4*(1-a) := by nlinarith
    linarith [residue_energy h hb,hb.energy,mul_le_mul_of_nonneg_left hz (sq_nonneg (n:ℝ))]
  have hs := Signs.sum_sq_bound univ (fun i : Fin n × Fin n =>
    ‖residue2 (axis u) a B i.1 i.2‖)
  simp only [Fintype.sum_prod_type,card_univ,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,← sq] at hs
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  apply hs.trans
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq
  rw [mul_pow,Real.sq_sqrt hτ]
  ring

end

end SteinerMaxima.Kernels
