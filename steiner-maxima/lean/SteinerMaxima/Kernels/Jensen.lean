module

public import SteinerMaxima.Kernels.Contractions
public import SteinerMaxima.Kernels.Amplitude

@[expose] public section

/-! Quadratic control of the two-place average in arity three. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

theorem average_bound (hp : Point u a) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = n) :
    ‖T1 (fun i => (w i:ℂ)) u / (n:ℂ)‖ ≤ 2 := by
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hp.posR,T1]
  apply (norm_sum_le _ _).trans
  rw [← hs,mul_comm,sum_mul]
  exact sum_le_sum fun i _ => by
    rw [smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (hp.bounded i) (hw i)

theorem average_square (hp : Point u a) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = n) :
    (n:ℝ) * ‖T1 (fun i => (w i:ℂ)) u / (n:ℂ)‖^2 ≤ ∑ i, w i * ‖u i‖^2 := by
  have he (i) : √(w i)*(√(w i)*‖u i‖) = w i*‖u i‖ := by
    rw [← mul_assoc,Real.mul_self_sqrt (hw i)]
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun i => √(w i))
    (fun i => √(w i)*‖u i‖)
  simp only [he,mul_pow,Real.sq_sqrt (hw _),hs] at hh
  have ht := norm_sum_le univ (fun i => (w i:ℂ) • u i)
  simp only [smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)] at ht
  have hn := hp.posR
  rw [T1,norm_div,Complex.norm_natCast,div_pow]
  field_simp
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hh

theorem pair_square3 (hp : Point u a) (hn : 3 ≤ n) (hE : IsDesign 3 E) :
    ∑ x, ∑ y, ‖lower3 (raw3 E) u x y‖^2 ≤ (n:ℝ)^2 := by
  apply le_of_mul_le_mul_left _ hp.posR
  rw [mul_sum]
  calc
    _ ≤ ∑ x, ∑ y, ∑ z, w3 E x y z * ‖u z‖^2 := by
      apply sum_le_sum
      intro x _
      rw [mul_sum]
      exact sum_le_sum fun y _ =>
        average_square hp (w3 E x y) (w3_nonneg E x y) (line3 hn hE x y)
    _ = _ := by
      have hh (x z : Fin n) : ∑ y, w3 E x y z = n := by
        simpa only [last3 E x z] using line3 hn hE x z
      have he (x : Fin n) : ∑ y, ∑ z, w3 E x y z * ‖u z‖^2 = (n:ℝ)^2 := by
        rw [sum_comm]
        simp only [← sum_mul,hh,← mul_sum,hp.unit]
        ring
      rw [sum_congr rfl (fun x _ => he x),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem pair3 (hn : 10 ≤ n) (hE : IsDesign 3 E) (hv : Peak (Laws.completion 3 E) ε v)
    (hp : Point (Directions.scaled v) (value (Laws.completion 3 E) v)) :
    Pair (Directions.scaled v) (value (Laws.completion 3 E) v)
      (lower3 (raw3 E) (Directions.scaled v)) := by
  refine ⟨lower3_sym (sym3 E) _,last_pair3 hp.pos hv,?_,pair_square3 hp (by omega) hE,diag3 E⟩
  intro x y
  exact (average_bound hp (w3 E x y) (w3_nonneg E x y) (line3 (by omega) hE x y)).trans (by norm_num)

end

end SteinerMaxima.Kernels
