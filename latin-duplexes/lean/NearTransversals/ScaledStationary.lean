module

public import NearTransversals.Triples
public import NearTransversals.Orthogonal

@[expose] public section

/-! The stationary equations in coordinates of mean square one. -/

namespace NearTransversals

open Finset
open scoped ComplexConjugate BigOperators

noncomputable section

variable {n : ℕ} {u a : Point n} {w : Array3 n} {lam : ℝ}

def scaled (u : Point n) : Point n := fun p => (Real.sqrt n : ℂ) * u p

def boxProd (a : Point n) (v : Box n) := ∏ i : Fin 3, a (i,v i)

def cubic (w : Array3 n) (a : Point n) := ∑ v, (probability w v : ℂ) * boxProd a v

def contract (w : Array3 n) (a : Point n) (i : Fin 3) (x : Fin n) :=
  ∑ y, ∑ z, (wheel w i x y z : ℂ) * a (i+1,y) * a (i+2,z)

structure Frame (w : Array3 n) (a : Point n) (lam : ℝ) : Prop where
  size : 0 < n
  square : ∀ i : Fin 3, ∑ x, ‖a (i,x)‖^2 = (n:ℝ)
  pos : 0 < lam
  le : lam ≤ 1
  coord : ∀ i x, contract w a i x = n * (lam:ℂ) * conj (a (i,x))

theorem sqrt_sq_complex (n : ℕ) : (Real.sqrt n : ℂ)^2 = n := by
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)

theorem sqrt_complex_ne (hn : 0 < n) : (Real.sqrt n : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (show (0:ℝ) < n by positivity)).ne'

theorem scaled_center (hn : 0 < n) : scaled (center n) = fun _ => 1 := by
  ext p
  simp [scaled,center,sqrt_complex_ne hn]

theorem UnitBlocks.scaled_square (h : UnitBlocks u) (i : Fin 3) :
    ∑ x, ‖scaled u (i,x)‖^2 = (n:ℝ) := by
  simp only [scaled,norm_mul,mul_pow,← mul_sum,h i,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (Nat.cast_nonneg n)]

theorem boxProd_put (a : Point n) (i : Fin 3) (x y z : Fin n) :
    boxProd a (put i x y z) = a (i,x) * a (i+1,y) * a (i+2,z) := by
  rw [boxProd,triple_prod i,put_first,put_second,put_third]

theorem form_box (w : Array3 n) (u : Point n) :
    form w u = (∑ v, (raw w v:ℂ) * boxProd u v) / (Real.sqrt n : ℂ) := by
  rw [form,box_sum 0]
  simp only [boxProd_put, ← mul_assoc]
  rfl

theorem form_scaled (hn : 0 < n) (w : Array3 n) (u : Point n) :
    form w u = cubic w (scaled u) := by
  have hh := sqrt_complex_ne hn
  rw [form_box,cubic,sum_div]
  refine sum_congr rfl fun v _ => ?_
  simp only [boxProd,scaled,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    probability,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [← sqrt_sq_complex]
  field_simp

theorem form_coord (w : Array3 n) (u : Point n) (i : Fin 3) (x : Fin n) :
    form w (replaceBlock u i (Pi.single x 1)) = contract w u i x / (Real.sqrt n : ℂ) := by
  have hn : i+1 ≠ i := by fin_cases i <;> decide
  have hp : i+2 ≠ i := by fin_cases i <;> decide
  rw [form_box,box_sum i]
  simp only [boxProd_put, replaceBlock, if_pos rfl, if_neg hn, if_neg hp, Pi.single_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ← sum_ite_irrel, sum_const_zero]
  simp [contract,wheel,mul_assoc]

theorem contract_scale (w : Array3 n) (u : Point n) (i : Fin 3) (x : Fin n) :
    contract w (scaled u) i x = n * contract w u i x := by
  rw [contract,contract,← sqrt_sq_complex]
  simp only [scaled,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Stationary.frame (h : Stationary w u lam) (hn : 0 < n) :
    Frame w (scaled u) lam where
  size := hn
  square := h.1.scaled_square
  pos := h.2.1
  le := h.2.2.1
  coord i x := by
    have hc := h.2.2.2 i x
    rw [form_coord,div_eq_iff (sqrt_complex_ne hn)] at hc
    rw [contract_scale,hc,scaled,map_mul,Complex.conj_ofReal]
    ring

theorem cubic_coord (w : Array3 n) (a : Point n) (i : Fin 3) :
    cubic w a = (∑ x, a (i,x) * contract w a i x) / (n:ℂ)^2 := by
  rw [cubic,box_sum i]
  simp only [boxProd_put, probability, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast,contract,wheel,mul_sum,sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Frame.cubic_eq (h : Frame w a lam) : cubic w a = (lam:ℂ) := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast h.size.ne'
  have hu : ∑ x, (‖a (0,x)‖:ℂ)^2 = (n:ℂ) := by exact_mod_cast h.square 0
  rw [cubic_coord w a 0]
  simp only [h.coord,mul_left_comm (a _),Complex.mul_conj',← mul_sum,hu]
  field_simp

end

end NearTransversals
