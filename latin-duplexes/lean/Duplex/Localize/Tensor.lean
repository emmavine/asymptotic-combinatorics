module

public import Duplex.Localize.Cap
public import SteinerMatchings.Localization.Integral

@[expose] public section

/-!
# The contractive tensor of a law with bounded pair densities

The three cyclic copies of the coefficients, divided by `√d`, have contractive flattenings. Hence the cubic form is transported with
the constant `3 √3 √d`.
-/

namespace Duplex.Localize
open Finset Duplex.Words Duplex.Gains Duplex.Points Duplex.Signs NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Localization
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d : ℝ}

/-- One flattening. -/
lemma flatten (hm : 0 < m) (hd : 1 ≤ d) (h : Regular g d μ) (i : Fin 3) (x : Fin m → ℂ) :
    ∑ y, ∑ z, ‖∑ a, (((m : ℝ) ^ 2 * μ (put i a y z) / √(m : ℝ) / √d : ℝ) : ℂ) * x a‖ ^ 2 ≤ ∑ a, ‖x a‖ ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have d0 : 0 < d := by linarith
  have rl := rowLaw_of_regular hm hd h
  have X : ∀ y z, 0 ≤ ∑ a, μ (put i a y z) * ‖x a‖ ^ 2 := fun y z => sum_nonneg fun a _ => mul_nonneg (h.nonneg _) (sq_nonneg _)
  have one : ∀ y z, ‖∑ a, (((m : ℝ) ^ 2 * μ (put i a y z) / √(m : ℝ) / √d : ℝ) : ℂ) * x a‖ ^ 2 ≤
      m * ∑ a, μ (put i a y z) * ‖x a‖ ^ 2 := by
    intro y z
    have h1 : ‖∑ a, (((m : ℝ) ^ 2 * μ (put i a y z) / √(m : ℝ) / √d : ℝ) : ℂ) * x a‖ ≤
        (m : ℝ) ^ 2 / √(m : ℝ) / √d * ∑ a, μ (put i a y z) * ‖x a‖ := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => ?_)
      have := h.nonneg (put i a y z)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring
    have h2 := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun a => μ (put i a y z) * ‖x a‖) (f := fun a => μ (put i a y z))
      (g := fun a => μ (put i a y z) * ‖x a‖ ^ 2) (fun a _ => h.nonneg _) (fun a _ => mul_nonneg (h.nonneg _) (sq_nonneg _))
      fun a _ => le_of_eq (by ring)
    have h3 := h2.trans (mul_le_mul_of_nonneg_right (rl.line i y z) (X y z))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hm'.le, Real.sq_sqrt d0.le]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    field_simp
  refine (sum_le_sum fun y _ => sum_le_sum fun z _ => one y z).trans_eq ?_
  have marg : ∀ a, ∑ y, ∑ z, μ (put i a y z) = 1 / m := by
    intro a
    have e : ∑ e : Triple m with e i = a, μ e = ∑ y, ∑ z, μ (put i a y z) := by
      rw [sum_filter, box_sum i, sum_eq_single a (fun b _ hb => ?_) (by simp)]
      · simp
      · exact sum_eq_zero fun y _ => sum_eq_zero fun z _ => by rw [put_first, if_neg hb]
    rw [← e, h.uniform]
  simp only [← mul_sum]
  rw [sum_congr rfl fun y _ => sum_comm, sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [← sum_mul]
  rw [marg]; field_simp

/-- The tensor. -/
def tensor (d : ℝ) (μ : Triple m → ℝ) : Prox.Tensor (Coord m) :=
  cyclicCopy fun x y z => (((m : ℝ) ^ 2 * μ ![x, y, z] / √(m : ℝ) / √d : ℝ) : ℂ)

theorem tensor_contractive (hm : 0 < m) (hd : 1 ≤ d) (h : Regular g d μ) : Contractive (tensor d μ) where
  cyclic := cyclicCopy_rotate _
  small z := by
    have e0 : ∀ x y z : Fin m, put 0 x y z = ![x, y, z] := fun x y z => by funext j; fin_cases j <;> rfl
    have e1 : ∀ x y z : Fin m, put 1 x y z = ![z, x, y] := fun x y z => by funext j; fin_cases j <;> rfl
    have e2 : ∀ x y z : Fin m, put 2 x y z = ![y, z, x] := fun x y z => by funext j; fin_cases j <;> rfl
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), pack_sq, EuclideanSpace.norm_sq_eq z, sum_coord (fun i => ‖z i‖^2), tensor,
      cyclicCopy_sum _ z (fun _ _ a => ‖a‖^2) (by simp)]
    have h0 := flatten hm hd h 0 fun x => z (0, x)
    have h1 := flatten hm hd h 1 fun x => z (1, x)
    have h2 := flatten hm hd h 2 fun x => z (2, x)
    simp only [e0, e1, e2] at h0 h1 h2
    linarith

theorem tensor_control (hm : 0 < m) (hd : 1 ≤ d) (h : Regular g d μ) : Control (quadratic (tensor d μ)) where
  toPositiveSquare := positive_quadratic _
  trace ha x := (tensor_contractive hm hd h).trace ha x

lemma tensor_tri (hm : 0 < m) (hd : 1 ≤ d) (z : Space (Coord m)) :
    tri (tensor d μ) z z z = 3 * (form (table μ) (readVec z) / (√d : ℂ)) := by
  rw [tensor, cyclicCopy_tri]
  congr 1
  simp only [triform, block, form, sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun t _ => ?_
  rw [table]; push_cast; ring

/-- The normalized cubic form. -/
def factor (μ : Triple m → ℝ) (z : Point m) : ℂ := (3 * √3 : ℝ) * form (table μ) z

theorem factor_transport (hm : 0 < m) (hd : 1 ≤ d) (h : Regular g d μ) :
    Transport (quadratic (tensor d μ)) (3 * √3 * √d) 3 (factor μ) := by
  intro x y R u hx hy hu hxy
  have ct := tensor_contractive hm hd h
  have R0 : 0 ≤ R := (norm_nonneg _).trans hx
  have d0 : 0 < √d := Real.sqrt_pos.mpr (by linarith)
  have key : ‖tri (tensor d μ) x x x - tri (tensor d μ) y y y‖ ≤ 3 * (u * R ^ 2) := by
    refine ct.delta x y fun b c hb hc => ?_
    have hb' : ‖b‖ ≤ R := by rcases hb with rfl | rfl <;> assumption
    have hc' : ‖c‖ ≤ R := by rcases hc with rfl | rfl <;> assumption
    rcases hxy with hxy | hxy
    · calc _ ≤ ‖x - y‖ * ‖b‖ * ‖c‖ := ct.tri_bound _ _ _
        _ ≤ u * R * R := by gcongr
        _ = _ := by ring
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
      calc _ ≤ ‖quadratic (tensor d μ) (x - y) (x - y)‖ * ‖b‖ ^ 2 * ‖c‖ ^ 2 := tri_sq_bound _ _ _ _
        _ ≤ u ^ 2 * R ^ 2 * R ^ 2 := by gcongr
        _ = _ := by ring
  rw [tensor_tri hm hd, tensor_tri hm hd] at key
  have e : factor μ (readVec x) - factor μ (readVec y) =
      ((√3 * √d : ℝ) : ℂ) * (3 * (form (table μ) (readVec x) / (√d : ℂ)) - 3 * (form (table μ) (readVec y) / (√d : ℂ))) := by
    have : (√d : ℂ) ≠ 0 := by exact_mod_cast d0.ne'
    rw [factor, factor]; push_cast; field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq ?_
  norm_num; ring

end

end Duplex.Localize
