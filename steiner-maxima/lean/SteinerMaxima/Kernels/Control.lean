module

public import SteinerMaxima.Kernels.Energy
public import SteinerMaxima.Kernels.Envelope

@[expose] public section

/-! The small mean of the pair cost and the remaining regularity fields. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

variable {S : Vec3 n} {Q : Vec4 n} {c e : ℝ}

theorem rho_eq (hc : 0 ≤ c) (R : Vec2 n) :
    ∑ x, rho (array c e R S Q) x = c/(n:ℝ)*(∑ x, ∑ y, ‖R x y‖) := by
  simp only [rho,array,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,
    Complex.norm_natCast,mul_sum]

theorem rate (hp : Point u a) (hb : Pair u a B) (hc : 0 ≤ c) (hc' : c ≤ 6) :
    ∑ x, rho (array c e (residue2 (axis u) a B) S Q) x ≤ 100 * n * √(1-a) := by
  rw [rho_eq hc]
  apply (mul_le_mul_of_nonneg_left (pair_mean hp hb) (by positivity : 0 ≤ c/(n:ℝ))).trans
  have hn := hp.posR
  calc
    _ = 2*c*((n:ℝ)*√(1-a)) := by field_simp
    _ ≤ _ := by
      rw [mul_assoc (100:ℝ)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem mean_bound (hp : Point u a) (hr : ∑ x, rho t x ≤ 100*n*√(1-a)) :
    ∑ x, rho t x ≤ (n:ℝ)/10^20 := by
  have hb : √(1-a) ≤ 1/10^22 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, hp.tiny.trans (by norm_num)⟩
  apply hr.trans
  exact (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 100*n)).trans_eq (by ring)

theorem regular (hp : Point u a) (hb : Pair u a B) (hc : 0 ≤ c) (hc' : c ≤ 6)
    (ht : t = array c e (residue2 (axis u) a B) S Q) (hcen : Centered u t)
    (hen : Envelope t) (hm : Mass t) : Rank.Regular u t (1-a) := by
  have hr : ∑ x, rho t x ≤ 100*n*√(1-a) := by rw [ht]; exact rate hp hb hc hc'
  have hc : Prices.Control u t (1-a) :=
    ⟨sub_nonneg.mpr hp.low,hp.unit,hp.bounded,hp.total,hm,mean_bound hp hr⟩
  exact ⟨hcen,hc,hen.four_bound,hen.piled,by linarith [hp.high],hr⟩

end

end SteinerMaxima.Kernels
