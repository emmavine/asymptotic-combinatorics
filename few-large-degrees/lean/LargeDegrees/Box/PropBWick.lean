module

public import LargeDegrees.Box.Basic
public import LargeDegrees.Generic.Phase

@[expose] public section

/-!
# Proposition B: the exponent `Ξ` and the cubic phase in independent variables

`Xi = E f₄ - E Φ₃² / 2`, and `Φ₃` is the cubic form of the tensor `Fc`.
-/

namespace LargeDegrees.Box

open MeasureTheory Matrix Finset BoundedDegree LargeDegrees.Spectral LargeDegrees.Constants LargeDegrees.Imported
  ProbabilityTheory
open scoped Real

noncomputable section

open scoped Classical

variable {N s d : ℕ} {H : SimpleGraph (Fin N)}

/-- `f₄ = c₄ Σ Y_e⁴`. -/
def f4 (H : SimpleGraph (Fin N)) (s d : ℕ) (g : Fin N → ℝ) : ℝ := c4 s d * ∑ e ∈ H.edgeFinset, Yv H s d e g ^ 4

lemma continuous_Yv (e : Sym2 (Fin N)) : Continuous (Yv H s d e) := by
  unfold Yv; exact continuous_const.dotProduct continuous_id

lemma continuous_sum_pow {f : Sym2 (Fin N) → (Fin N → ℝ) → ℝ} (hf : ∀ e, Continuous (f e)) (c : ℝ) (k : ℕ)
    (E : Finset (Sym2 (Fin N))) : Continuous fun g => c * ∑ e ∈ E, f e g ^ k := by
  have h : Continuous fun g => ∑ e ∈ E, f e g ^ k := continuous_finsetSum E fun e _ => (hf e).pow k
  exact continuous_const.mul h

lemma continuous_Phi3 : Continuous (Phi3 H s d) := continuous_sum_pow (fun e => continuous_Yv e) _ 3 _

lemma continuous_f4 : Continuous (f4 H s d) := continuous_sum_pow (fun e => continuous_Yv e) _ 4 _

/-! ### The tensor -/

lemma Fc_symm (H : SimpleGraph (Fin N)) (s d : ℕ) : Generic.Symm3 (Fc H s d) := by
  constructor
  · intro a b c
    rw [Fc, Fc, sum_congr rfl fun e _ => show ell H s d e a * ell H s d e b * ell H s d e c
      = ell H s d e b * ell H s d e a * ell H s d e c by ring]
  · intro a b c
    rw [Fc, Fc, sum_congr rfl fun e _ => show ell H s d e a * ell H s d e b * ell H s d e c
      = ell H s d e a * ell H s d e c * ell H s d e b by ring]

lemma cubic_Fc (g : Fin N → ℝ) : Generic.cubic (Fc H s d) g = Phi3 H s d g := by
  have h : ∀ e, Yv H s d e g ^ 3
      = ∑ a, ∑ b, ∑ c, ell H s d e a * ell H s d e b * ell H s d e c * (g a * g b * g c) := fun e => by
    rw [pow_succ, pow_two, Yv, dotProduct, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by ring
  have h2 : ∑ e ∈ H.edgeFinset, Yv H s d e g ^ 3 = ∑ a, ∑ b, ∑ c,
      (∑ e ∈ H.edgeFinset, ell H s d e a * ell H s d e b * ell H s d e c) * (g a * g b * g c) := by
    rw [sum_congr rfl fun e _ => h e, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c _ => by rw [sum_mul]
  rw [Phi3, h2, Generic.cubic, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun c _ => by rw [Fc]; ring

/-! ### The exponent -/

lemma edgeForm_T (e : Sym2 (Fin N)) (g : Fin N → ℝ) (n : Num N s d) :
    edgeForm H e (((√(2 * s))⁻¹ • Tm H s) *ᵥ g) = √(LL s d / 2) * Yv H s d e g := by
  have h1 : (fun v => inc H v e) ⬝ᵥ Tm H s *ᵥ g = (Tm H s *ᵥ fun v => inc H v e) ⬝ᵥ g := by
    rw [dotProduct_mulVec, ← mulVec_transpose, Tm_symm]
  rw [edgeForm, smul_mulVec, dotProduct_smul, h1, Yv, ell, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have a := Real.sqrt_pos.2 n.Ls0
  have s0 := n.s0
  have b : 0 < √(2 * s) := Real.sqrt_pos.2 (by positivity)
  rw [← div_eq_mul_inv, eq_div_iff a.ne', inv_mul_eq_iff_eq_mul₀ b.ne', ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- `Ξ = E f₄ - E Φ₃² / 2`. -/
theorem Xi_eq_std (D : Diag H s) (n : Num N s d) :
    Xi H s d = ∫ g, f4 H s d g ∂std (Fin N) - (∫ g, Phi3 H s d g ^ 2 ∂std (Fin N)) / 2 := by
  have s0 := n.s0
  have L0 := n.L0
  set T : Matrix (Fin N) (Fin N) ℝ := (√(2 * s))⁻¹ • Tm H s with hTdef
  have hT : Tᵀ * ((2 : ℝ) • Qm H s) * T = 1 := by
    have h2 : (√(2 * s))⁻¹ * (√(2 * s))⁻¹ = (2 * (s : ℝ))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [hTdef, transpose_smul, Tm_symm]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, D.TQT n]
    rw [show (√(2 * s))⁻¹ * (2 * (√(2 * s))⁻¹ * s) = (√(2 * s))⁻¹ * (√(2 * s))⁻¹ * (2 * s) by ring, h2,
      inv_mul_cancel₀ (by positivity), one_smul]
  have ce : ∀ e, Continuous (edgeForm H e) := fun e => continuous_const.dotProduct continuous_id
  have cu : Continuous (uPoly H (LL s d)) := continuous_sum_pow ce _ 4 _
  have cv : Continuous fun x => vPoly H ((d : ℝ) / s) (LL s d) x ^ 2 := (continuous_sum_pow ce _ 3 _).pow 2
  have k2 : √(LL s d / 2) ^ 2 = LL s d / 2 := Real.sq_sqrt (by positivity)
  have k4 : √(LL s d / 2) ^ 4 = LL s d ^ 2 / 4 := by
    rw [show √(LL s d / 2) ^ 4 = (√(LL s d / 2) ^ 2) ^ 2 by ring, k2]; ring
  have k6 : (√(LL s d / 2) ^ 3) ^ 2 = LL s d ^ 3 / 8 := by
    rw [show (√(LL s d / 2) ^ 3) ^ 2 = (√(LL s d / 2) ^ 2) ^ 3 by ring, k2]; ring
  have hu : ∀ g, uPoly H (LL s d) (T *ᵥ g) = LL s d ^ 2 / 4 * f4 H s d g := fun g => by
    simp_rw [uPoly, hTdef, edgeForm_T _ g n, mul_pow, ← mul_sum, k4, f4, c4]
    ring
  have hv : ∀ g, vPoly H ((d : ℝ) / s) (LL s d) (T *ᵥ g) ^ 2 = LL s d ^ 3 / 8 * Phi3 H s d g ^ 2 := fun g => by
    simp_rw [vPoly, hTdef, edgeForm_T _ g n, mul_pow (√(LL s d / 2)), ← mul_sum, Phi3, c3]
    rw [← k6]
    ring
  have hL : (d : ℝ) / s * (1 - (d : ℝ) / s) = LL s d := rfl
  rw [Xi, hL, Gexp_eq_std hT _ cu, Gexp_eq_std hT _ cv]
  simp_rw [hu, hv, integral_const_mul]
  field_simp
  ring

end

end LargeDegrees.Box
