module

public import BoundedDegree.Local.Core.Polymers.Matrix

@[expose] public section

/-!
# `X = (1 - t B V)⁻¹` and `Σ = X t B`
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open BoundedDegree.Local.Core.Poly
open Finset Complex MeasureTheory Matrix
open scoped Real Topology

noncomputable section

variable {N : ℕ}

lemma Op_row {θ : ℝ} (θ0 : 0 ≤ θ) {Y : Matrix (Fin N) (Fin N) ℂ} (h : Op θ (fun u v => Y u v))
    (u : Fin N) : ∑ v, ‖Y u v‖ ≤ θ * N := by
  set x : Fin N → ℂ := fun v => if Y u v = 0 then 0 else (‖Y u v‖ : ℂ) / Y u v with hx
  have x1 : ∀ v, ‖x v‖ ≤ 1 := by
    intro v
    simp only [hx]
    split_ifs with z
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 z)]
  have e : ∑ v, Y u v * x v = ((∑ v, ‖Y u v‖ : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun v _ => ?_
    simp only [hx]
    split_ifs with z
    · simp [z]
    · field_simp
  have s0 : 0 ≤ ∑ v, ‖Y u v‖ := sum_nonneg fun _ _ => norm_nonneg _
  have a : (∑ v, ‖Y u v‖) ^ 2 ≤ θ ^ 2 * N := by
    have h1 : ∑ w, ‖∑ v, Y w v * x v‖ ^ 2 ≤ θ ^ 2 * ∑ v, ‖x v‖ ^ 2 := h x
    have h2 : ‖∑ v, Y u v * x v‖ ^ 2 ≤ ∑ w, ‖∑ v, Y w v * x v‖ ^ 2 :=
      single_le_sum (f := fun w => ‖∑ v, Y w v * x v‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ u)
    rw [e, Complex.norm_real, Real.norm_of_nonneg s0] at h2
    refine (h2.trans h1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (sum_le_sum fun v _ => pow_le_one₀ (n := 2) (norm_nonneg _) (x1 v)).trans (le_of_eq ?_)
    simp
  have b : θ ^ 2 * N ≤ (θ * N) ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · simp [h0]
    · have : (1:ℝ) ≤ N := by exact_mod_cast h0
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have c := a.trans b
  have d : 0 ≤ θ * (N:ℝ) := mul_nonneg θ0 (Nat.cast_nonneg _)
  exact (sq_le_sq₀ s0 d).1 c

lemma Op_mul {a b : ℝ} {Y Z : Matrix (Fin N) (Fin N) ℂ} (hY : Op a (fun u v => Y u v))
    (hZ : Op b (fun u v => Z u v)) : Op (a * b) (fun u v => (Y * Z) u v) := by
  intro x
  have e : ∀ u, ∑ v, (Y * Z) u v * x v = ∑ w, Y u w * ∑ v, Z w v * x v := by
    intro u
    simp only [Matrix.mul_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => by ring
  simp only [e]
  refine (hY fun w => ∑ v, Z w v * x v).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hZ x) (sq_nonneg _)

lemma row_mul {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) {Y Z : Matrix (Fin N) (Fin N) ℂ}
    (hY : ∀ u, ∑ v, ‖Y u v‖ ≤ a) (hZ : ∀ u, ∑ v, ‖Z u v‖ ≤ b) (u : Fin N) :
    ∑ v, ‖(Y * Z) u v‖ ≤ a * b := by
  have h1 : ∀ v, ‖(Y * Z) u v‖ ≤ ∑ w, ‖Y u w‖ * ‖Z w v‖ := by
    intro v
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun w _ => norm_mul _ _))
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_comm]
  simp only [← mul_sum]
  refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hZ w) (norm_nonneg _)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hY u) b0

section
variable {A : Matrix (Fin N) (Fin N) ℂ} {θ r : ℝ} (θ0 : 0 ≤ θ) (θ2 : θ ≤ 1 / 2)
  (hA : Op θ (fun u v => A u v))
include θ0 θ2 hA

lemma sq_le_of (x y : Fin N → ℂ) (e : ∀ u, y u = x u + ∑ v, A u v * y v) :
    ∑ u, ‖y u‖ ^ 2 ≤ 4 * ∑ u, ‖x u‖ ^ 2 := by
  have h1 : ∀ u, ‖y u‖ ^ 2 ≤ 2 * ‖x u‖ ^ 2 + 2 * ‖∑ v, A u v * y v‖ ^ 2 := by
    intro u
    have t : ‖y u‖ ≤ ‖x u‖ + ‖∑ v, A u v * y v‖ := by
      conv_lhs => rw [e u]
      exact norm_add_le _ _
    have := pow_le_pow_left₀ (norm_nonneg _) t 2
    nlinarith [sq_nonneg (‖x u‖ - ‖∑ v, A u v * y v‖)]
  have h2 := sum_le_sum (s := univ) fun u (_ : u ∈ univ) => h1 u
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
  have h3 := hA y
  have s0 : 0 ≤ ∑ u, ‖y u‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have t2 : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have := mul_le_mul_of_nonneg_right t2 s0
  linarith

lemma unit_one_sub : IsUnit (1 - A) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have e : ∀ u, (x - y) u = (0 : Fin N → ℂ) u + ∑ v, A u v * (x - y) v := by
    intro u
    have h : (1 - A).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    rw [Pi.zero_apply, zero_add]
    exact congrFun h u
  have b := sq_le_of θ0 θ2 hA 0 (x - y) e
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero, mul_zero] at b
  have z : ∀ u, ‖(x - y) u‖ ^ 2 = 0 := fun u =>
    (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
      (le_antisymm b (sum_nonneg fun _ _ => sq_nonneg _)) u (mem_univ _)
  funext u
  have := z u
  rw [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at this
  exact this

lemma inv_eqs : (1 - A)⁻¹ = 1 + A * (1 - A)⁻¹ ∧ (1 - A)⁻¹ = 1 + (1 - A)⁻¹ * A := by
  have u := (Matrix.isUnit_iff_isUnit_det _).1 (unit_one_sub θ0 θ2 hA)
  have h1 := Matrix.mul_nonsing_inv _ u
  have h2 := Matrix.nonsing_inv_mul _ u
  rw [sub_mul, one_mul] at h1
  rw [mul_sub, mul_one] at h2
  exact ⟨sub_eq_iff_eq_add.1 h1, sub_eq_iff_eq_add.1 h2⟩

lemma inv_op : Op 2 (fun u v => (1 - A)⁻¹ u v) := by
  intro x
  have h := (inv_eqs θ0 θ2 hA).1
  have e : ∀ u, (1 - A)⁻¹.mulVec x u = x u + ∑ v, A u v * (1 - A)⁻¹.mulVec x v := by
    intro u
    conv_lhs => rw [h]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have b := sq_le_of θ0 θ2 hA x _ e
  norm_num
  exact b

lemma pow_op (k : ℕ) : Op (θ ^ k) (fun u v => (A ^ k) u v) := by
  induction k with
  | zero =>
    intro x
    simp [Matrix.one_apply, ite_mul]
  | succ k ih =>
    rw [pow_succ A, pow_succ θ]
    exact Op_mul ih hA

lemma inv_row (hr : ∀ u, ∑ v, ‖A u v‖ ≤ r) (r1 : 1 ≤ r) (K : ℕ) (hK : (N:ℝ) * θ ^ K ≤ 1)
    (u : Fin N) : ∑ v, ‖(1 - A)⁻¹ u v‖ ≤ K * r ^ K + 2 := by
  set X := (1 - A)⁻¹ with hX
  have h := (inv_eqs θ0 θ2 hA).1
  rw [← hX] at h
  have r0 : 0 ≤ r := zero_le_one.trans r1
  have dec : ∀ k, X = (∑ i ∈ range k, A ^ i) + A ^ k * X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [ih]
      rw [sum_range_succ, add_assoc]
      congr 1
      conv_lhs => rw [h]
      rw [mul_add, mul_one, pow_succ, Matrix.mul_assoc]
  have prow : ∀ k w, ∑ v, ‖(A ^ k) w v‖ ≤ r ^ k := by
    intro k
    induction k with
    | zero =>
      intro w
      simp [Matrix.one_apply, apply_ite norm]
    | succ k ih =>
      intro w
      rw [pow_succ, pow_succ]
      exact row_mul (pow_nonneg r0 _) r0 ih hr w
  have tail : ∑ v, ‖(A ^ K * X) u v‖ ≤ 2 := by
    have o := Op_mul (pow_op θ0 θ2 hA K) (inv_op θ0 θ2 hA)
    rw [← hX] at o
    refine (Op_row (mul_nonneg (pow_nonneg θ0 _) zero_le_two) o u).trans ?_
    have := mul_le_mul_of_nonneg_left hK zero_le_two
    nlinarith
  have e : ∀ v, X u v = (∑ i ∈ range K, (A ^ i) u v) + (A ^ K * X) u v := by
    intro v
    conv_lhs => rw [dec K]
    rw [Matrix.add_apply, Matrix.sum_apply]
  have b : ∀ v, ‖X u v‖ ≤ (∑ i ∈ range K, ‖(A ^ i) u v‖) + ‖(A ^ K * X) u v‖ := by
    intro v
    rw [e v]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
  refine (sum_le_sum fun v _ => b v).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ tail
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => r ^ K) fun i hi => ?_).trans ?_
  · exact (prow i u).trans (pow_le_pow_right₀ r1 (mem_range.1 hi).le)
  · rw [sum_const, card_range, nsmul_eq_mul]

end

/-! ## The matrices of the model -/

section
variable (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (V : Fin N → ℂ) (t : ℂ)

def Bt : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun u v => t * (BC G S j u v : ℂ)

def Xm : Matrix (Fin N) (Fin N) ℂ := (1 - Bt G S j t * diagonal V)⁻¹

def Sg : Matrix (Fin N) (Fin N) ℂ := Xm G S j V t * Bt G S j t

structure MatHyp (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (V : Fin N → ℂ) (t : ℂ)
    (T θ0 W0 : ℝ) (K : ℕ) : Prop where
  reg : IsRegular G j
  j0 : 0 < j
  N0 : 0 < N
  norm : SmallNorm j rho0 G Sᶜ
  T1 : 1 ≤ T
  W1 : 1 ≤ W0
  t : ‖t‖ ≤ T
  V : ∀ v, ‖V v‖ ≤ W0
  θ : (j:ℝ) ^ (-rho0) ≤ θ0
  small : T * W0 * θ0 ≤ 1 / 2
  K : (N:ℝ) * (T * W0 * θ0) ^ K ≤ 1

variable {G S j V t} {T θ0 W0 : ℝ} {K : ℕ} (h : MatHyp G S j V t T θ0 W0 K)
include h

lemma θ00 : 0 ≤ θ0 := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans h.θ

lemma B_op : Op θ0 (fun u v => (BC G S j u v : ℂ)) := by
  have e : (fun u v => (BC G S j u v : ℂ))
      = specMat (bbC G S j) (fun k => (muuC G S j k : ℂ)) := by
    funext u v
    unfold specMat
    rw [BC_spec]
    push_cast
    rfl
  rw [e]
  refine op_spec _ _ fun k => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (muuC_le h.norm k).trans h.θ

lemma Bt_op : Op (T * θ0) (fun u v => Bt G S j t u v) := by
  intro x
  have e : ∀ u, ∑ v, Bt G S j t u v * x v = t * ∑ v, (BC G S j u v : ℂ) * x v := by
    intro u
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by simp only [Bt, Matrix.of_apply]; ring
  simp only [e, norm_mul, mul_pow]
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h.t 2) (B_op h x)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

lemma D_op : Op W0 (fun u v => diagonal V u v) := by
  intro x
  have e : ∀ u, ∑ v, diagonal V u v * x v = V u * x u := fun u => by
    simp [diagonal_apply, ite_mul]
  simp only [e, norm_mul, mul_pow]
  rw [mul_sum]
  exact sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.V u) 2) (sq_nonneg _)

lemma A_op : Op (T * W0 * θ0) (fun u v => (Bt G S j t * diagonal V) u v) ∧
    Op (T * W0 * θ0) (fun u v => (diagonal V * Bt G S j t) u v) := by
  constructor
  · have := Op_mul (Bt_op h) (D_op h)
    rwa [show T * θ0 * W0 = T * W0 * θ0 by ring] at this
  · have := Op_mul (D_op h) (Bt_op h)
    rwa [show W0 * (T * θ0) = T * W0 * θ0 by ring] at this

lemma Bt_row (u : Fin N) : ∑ v, ‖Bt G S j t u v‖ ≤ 2 * T := by
  have e : ∀ v, ‖Bt G S j t u v‖ = ‖t‖ * |BC G S j u v| := fun v => by
    simp [Bt, Real.norm_eq_abs]
  simp only [e, ← mul_sum]
  rw [mul_comm 2]
  exact mul_le_mul h.t (BC_abs_row S h.reg h.j0 h.N0 u) (sum_nonneg fun _ _ => abs_nonneg _)
    (zero_le_one.trans h.T1)

lemma D_row (u : Fin N) : ∑ v, ‖diagonal V u v‖ ≤ W0 := by
  have e : ∑ v, ‖diagonal V u v‖ = ‖V u‖ := by
    simp [diagonal_apply, apply_ite norm]
  rw [e]; exact h.V u

lemma A_row : (∀ u, ∑ v, ‖(Bt G S j t * diagonal V) u v‖ ≤ 2 * T * W0) ∧
    (∀ u, ∑ v, ‖(diagonal V * Bt G S j t) u v‖ ≤ 2 * T * W0) := by
  have T0 : 0 ≤ T := zero_le_one.trans h.T1
  have W00 : 0 ≤ W0 := zero_le_one.trans h.W1
  constructor
  · exact fun u => row_mul (by positivity) W00 (Bt_row h) (D_row h) u
  · intro u
    have := row_mul W00 (by positivity) (D_row h) (Bt_row h) u
    linarith

lemma nonneg_θ : 0 ≤ T * W0 * θ0 :=
  mul_nonneg (mul_nonneg (zero_le_one.trans h.T1) (zero_le_one.trans h.W1)) (θ00 h)

lemma one_le_r : 1 ≤ 2 * T * W0 := by
  have := mul_le_mul h.T1 h.W1 zero_le_one (zero_le_one.trans h.T1)
  linarith

lemma Xm_transpose : (Xm G S j V t)ᵀ = (1 - diagonal V * Bt G S j t)⁻¹ := by
  unfold Xm
  rw [transpose_nonsing_inv, transpose_sub, transpose_one, transpose_mul, diagonal_transpose]
  congr 3
  ext u v
  simp only [transpose_apply, Bt, Matrix.of_apply]
  have := (BC_herm G S j).apply u v
  rw [star_trivial] at this
  rw [this]

lemma Xm_row (u : Fin N) : ∑ v, ‖Xm G S j V t u v‖ ≤ K * (2 * T * W0) ^ K + 2 :=
  inv_row (nonneg_θ h) h.small (A_op h).1 (A_row h).1 (one_le_r h) K h.K u

lemma Xm_col (v : Fin N) : ∑ u, ‖Xm G S j V t u v‖ ≤ K * (2 * T * W0) ^ K + 2 := by
  have := inv_row (nonneg_θ h) h.small (A_op h).2 (A_row h).2 (one_le_r h) K h.K v
  rw [← Xm_transpose h] at this
  exact this

lemma Xm_eq : Xm G S j V t = 1 + Sg G S j V t * diagonal V := by
  have := (inv_eqs (nonneg_θ h) h.small (A_op h).1).2
  unfold Sg
  rw [Matrix.mul_assoc]
  exact this

lemma Sg_symm (u v : Fin N) : Sg G S j V t u v = Sg G S j V t v u := by
  have u1 := (Matrix.isUnit_iff_isUnit_det _).1 (unit_one_sub (nonneg_θ h) h.small (A_op h).1)
  have u2 := (Matrix.isUnit_iff_isUnit_det _).1 (unit_one_sub (nonneg_θ h) h.small (A_op h).2)
  have c : (1 - Bt G S j t * diagonal V) * Bt G S j t = Bt G S j t * (1 - diagonal V * Bt G S j t) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
  have e : Sg G S j V t = Bt G S j t * (1 - diagonal V * Bt G S j t)⁻¹ := by
    have h1 := congrArg (fun M => (1 - Bt G S j t * diagonal V)⁻¹ * M
      * (1 - diagonal V * Bt G S j t)⁻¹) c
    simp only [← Matrix.mul_assoc] at h1
    rw [Matrix.nonsing_inv_mul _ u1, one_mul, Matrix.mul_assoc _ (1 - diagonal V * Bt G S j t),
      Matrix.mul_nonsing_inv _ u2, mul_one] at h1
    exact h1.symm
  have tr : (Sg G S j V t)ᵀ = Sg G S j V t := by
    conv_lhs => unfold Sg
    rw [transpose_mul, Xm_transpose h, e]
    congr 1
    ext a b
    simp only [transpose_apply, Bt, Matrix.of_apply]
    have := (BC_herm G S j).apply a b
    rw [star_trivial] at this
    rw [this]
  conv_lhs => rw [← tr]
  rfl

lemma Sg_op : Op (2 * T * θ0) (fun u v => Sg G S j V t u v) := by
  have := Op_mul (inv_op (nonneg_θ h) h.small (A_op h).1) (Bt_op h)
  rwa [← mul_assoc] at this

lemma Sg_row (u : Fin N) : ∑ v, ‖Sg G S j V t u v‖ ≤ (K * (2 * T * W0) ^ K + 2) * (2 * T) := by
  have T0 : 0 ≤ T := zero_le_one.trans h.T1
  have W00 : 0 ≤ W0 := zero_le_one.trans h.W1
  exact row_mul (by positivity) (by positivity) (Xm_row h) (Bt_row h) u

end

end

end BoundedDegree.Local.Core.Shift
