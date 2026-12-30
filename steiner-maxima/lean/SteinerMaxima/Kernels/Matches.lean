module

public import SteinerMaxima.Kernels.Weights
public import SteinerMaxima.Kernels.Majorants

@[expose] public section

/-! The scalar and cubic approximation in the two arities. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

open Mean

theorem scalar3 (hn : 0 < n) (hv : Peak (Laws.completion 3 E) ε v) :
    ∑ p, (Mean.val (weights E) p : ℂ) * phase3 (Directions.scaled v) p =
      (value (Laws.completion 3 E) v : ℂ) := by
  rw [← hv.real,formula3 hn]
  simp only [Mean.val,weights,phase3,Fintype.sum_prod_type,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_natCast,T3,T2,T1,raw3,smul_eq_mul,mul_sum,sum_div]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

theorem match3 (hn : 3 ≤ n) (hE : IsDesign 3 E) (hv : Peak (Laws.completion 3 E) ε v)
    (hp : Point (Directions.scaled v) (value (Laws.completion 3 E) v))
    (hb : Pair (Directions.scaled v) (value (Laws.completion 3 E) v) B) :
    let u := Directions.scaled v
    let a := value (Laws.completion 3 E) v
    Match (weights E) 1 u (rows3 u a B (raw3 E)) (1-a) := by
  intro u a
  refine ⟨law3 hn hE,?_,?_⟩
  · rw [one_mul,sub_sub_cancel]
    exact scalar3 hp.pos hv
  · rintro ⟨x,y,z⟩
    have hh : (n:ℂ) * (Mean.val (weights E) (x,y,z):ℂ) = raw3 E x y z / (n:ℂ)^2 := by
      have hne := hp.nonzero
      simp only [weights,Mean.val,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,raw3]
      field_simp
    rw [hh]
    exact (close3 hp hb E x y z).trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem match4 (hp : Point u a) (hb : Pair u a B) (hc : ∀ i j k, ‖C i j k‖ ≤ 2)
    (D : Vec4 n) : Match 0 0 u (rows4 u a B C D) (1-a) := by
  refine ⟨law4 n,?_,?_⟩
  · simp [Mean.val]
  · rintro ⟨x,y,z⟩
    simp only [Mean.val,Pi.zero_apply,Complex.ofReal_zero,mul_zero,sub_zero]
    exact (small_three4 hp hb hc D x y z).trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))

end

end SteinerMaxima.Kernels
