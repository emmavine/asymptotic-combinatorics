module

public import HamRows.Steps

/-!
# The logarithm of a determinant

`φ(s) = log det (1 + s X)` has the derivative `tr ((1 + s X)⁻¹ X)`. The resolvent is expanded; the rest is estimated by
`|tr (A B)| ≤ ‖A‖ ‖B‖` for the Hilbert-Schmidt norms. No eigenvalues are used.
-/

@[expose] public section

namespace HamRows.Det

open Finset Matrix Polynomial
open scoped Classical

variable {n : ℕ}

/-! ## The Hilbert-Schmidt norm -/

/-- The sum of the squares of the entries. -/
def F2 (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ c, ∑ d, A c d ^ 2

theorem F2_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ F2 A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem norm2_sq (v : Fin n → ℝ) : Spectre.norm2 v ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem norm2_nonneg (v : Fin n → ℝ) : 0 ≤ Spectre.norm2 v := Real.sqrt_nonneg _

/-- By columns. -/
theorem F2_col (A : Matrix (Fin n) (Fin n) ℝ) : F2 A = ∑ d, Spectre.norm2 (fun c => A c d) ^ 2 := by
  unfold F2
  rw [sum_comm]
  exact sum_congr rfl fun d _ => (norm2_sq _).symm

theorem trace_sq (A B : Matrix (Fin n) (Fin n) ℝ) : (A * B).trace ^ 2 ≤ F2 A * F2 B := by
  have e : (A * B).trace = ∑ p : Fin n × Fin n, A p.1 p.2 * B p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun c _ => Matrix.mul_apply
  have a : F2 A = ∑ p : Fin n × Fin n, A p.1 p.2 ^ 2 := by rw [Fintype.sum_prod_type]; rfl
  have b : F2 B = ∑ p : Fin n × Fin n, B p.2 p.1 ^ 2 := by rw [Fintype.sum_prod_type, sum_comm]; rfl
  rw [e, a, b]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- `|tr (A B)| ≤ c x` if both norms are at most `√c x`. -/
theorem trace_le {A B : Matrix (Fin n) (Fin n) ℝ} {x y z : ℝ} (hz : 0 ≤ z) (ha : F2 A ≤ x) (hb : F2 B ≤ y) (h : x * y ≤ z ^ 2) :
    |(A * B).trace| ≤ z := by
  refine abs_le_of_sq_le_sq ?_ hz
  exact (trace_sq A B).trans ((mul_le_mul ha hb (F2_nonneg B) ((F2_nonneg A).trans ha)).trans h)

/-- `‖X v‖ ≤ a ‖v‖`. -/
def Op (X : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) : Prop := ∀ v : Fin n → ℝ, Spectre.norm2 (X.mulVec v) ≤ a * Spectre.norm2 v

theorem F2_mul {X : Matrix (Fin n) (Fin n) ℝ} {a : ℝ} (h : Op X a) (B : Matrix (Fin n) (Fin n) ℝ) : F2 (X * B) ≤ a ^ 2 * F2 B := by
  rw [F2_col, F2_col, mul_sum]
  refine sum_le_sum fun d _ => ?_
  have e : (fun c => (X * B) c d) = X.mulVec fun c => B c d := by
    funext c; rw [Matrix.mul_apply]; rfl
  rw [e, ← mul_pow]
  exact pow_le_pow_left₀ (norm2_nonneg _) (h _) 2

theorem norm2_add (v w : Fin n → ℝ) : Spectre.norm2 (v + w) ≤ Spectre.norm2 v + Spectre.norm2 w := by
  have h := norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 w)
  have e : ∀ u : Fin n → ℝ, ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ = Spectre.norm2 u := fun u => by
    rw [EuclideanSpace.norm_eq]; unfold Spectre.norm2; simp
  rw [← WithLp.toLp_add, e, e, e] at h
  exact h

theorem norm2_smul (s : ℝ) (v : Fin n → ℝ) : Spectre.norm2 (s • v) = |s| * Spectre.norm2 v := by
  unfold Spectre.norm2
  have : ∑ i, (s • v) i ^ 2 = s ^ 2 * ∑ i, v i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

section Resolvent

variable {X : Matrix (Fin n) (Fin n) ℝ} {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) (h : Op X a) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
include a0 a1 h s0 s1

/-- `‖w‖ ≤ 2 ‖(1 + s X) w‖`. -/
theorem lower_bound (w : Fin n → ℝ) : Spectre.norm2 w ≤ 2 * Spectre.norm2 ((1 + s • X).mulVec w) := by
  have e : w = (1 + s • X).mulVec w + (-s) • X.mulVec w := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, neg_smul, add_neg_cancel_right]
  have h1 := norm2_add ((1 + s • X).mulVec w) ((-s) • X.mulVec w)
  rw [← e, norm2_smul, abs_neg, abs_of_nonneg s0] at h1
  have h2 := norm2_nonneg w
  have h3 : s * Spectre.norm2 (X.mulVec w) ≤ 1 / 2 * Spectre.norm2 w := by
    calc s * Spectre.norm2 (X.mulVec w) ≤ 1 * Spectre.norm2 (X.mulVec w) := mul_le_mul_of_nonneg_right s1 (norm2_nonneg _)
      _ ≤ a * Spectre.norm2 w := by rw [one_mul]; exact h w
      _ ≤ _ := mul_le_mul_of_nonneg_right a1 h2
  linarith

theorem det_ne : (1 + s • X).det ≠ 0 := by
  intro q
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  have h1 := lower_bound a0 a1 h s0 s1 v
  have z : Spectre.norm2 (0 : Fin n → ℝ) = 0 := by unfold Spectre.norm2; simp
  rw [e, z, mul_zero] at h1
  have h2 := norm2_sq v
  rw [le_antisymm h1 (norm2_nonneg v)] at h2
  refine hv (funext fun i => ?_)
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).1 (h2.symm.trans (by norm_num)) i (mem_univ i)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

theorem inv_mul : (1 + s • X)⁻¹ * (1 + s • X) = 1 := Matrix.nonsing_inv_mul _ (det_ne a0 a1 h s0 s1).isUnit
theorem mul_inv : (1 + s • X) * (1 + s • X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (det_ne a0 a1 h s0 s1).isUnit

/-- The resolvent is bounded by `2`. -/
theorem F2_res (B : Matrix (Fin n) (Fin n) ℝ) : F2 ((1 + s • X)⁻¹ * B) ≤ 4 * F2 B := by
  have e : B = (1 + s • X) * ((1 + s • X)⁻¹ * B) := by rw [← Matrix.mul_assoc, mul_inv a0 a1 h s0 s1, Matrix.one_mul]
  generalize (1 + s • X)⁻¹ * B = D at e ⊢
  rw [e, F2_col, F2_col, mul_sum]
  refine sum_le_sum fun d _ => ?_
  have h1 := lower_bound a0 a1 h s0 s1 fun c => D c d
  have h2 : (fun c => ((1 + s • X) * D) c d) = (1 + s • X).mulVec fun c => D c d := by
    funext c; rw [Matrix.mul_apply]; rfl
  rw [h2]
  calc _ ≤ (2 * Spectre.norm2 ((1 + s • X).mulVec fun c => D c d)) ^ 2 := pow_le_pow_left₀ (norm2_nonneg _) h1 2
    _ = _ := by ring

/-- One step of the expansion of the resolvent. -/
theorem res_step (B : Matrix (Fin n) (Fin n) ℝ) : (1 + s • X)⁻¹ * B = B - s • ((1 + s • X)⁻¹ * (X * B)) := by
  have e := congrArg (fun M => M * B) (inv_mul a0 a1 h s0 s1)
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at e
  exact eq_sub_of_add_eq e

theorem trace_one : |((1 + s • X)⁻¹ * X).trace - X.trace| ≤ 2 * s * F2 X := by
  have e : ((1 + s • X)⁻¹ * X).trace - X.trace = -(s * (((1 + s • X)⁻¹ * X) * X).trace) := by
    have t := congrArg Matrix.trace (res_step a0 a1 h s0 s1 X)
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at t
    rw [t, Matrix.mul_assoc (1 + s • X)⁻¹ X X]; ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg s0]
  have b : |(((1 + s • X)⁻¹ * X) * X).trace| ≤ 2 * F2 X :=
    trace_le (by have := F2_nonneg X; linarith) (F2_res a0 a1 h s0 s1 X) le_rfl (le_of_eq (by ring))
  calc _ ≤ s * (2 * F2 X) := mul_le_mul_of_nonneg_left b s0
    _ = _ := by ring

theorem trace_three : |((1 + s • X)⁻¹ * X).trace - (X.trace - s * (X ^ 2).trace + s ^ 2 * (X ^ 3).trace)| ≤ 2 * s ^ 3 * (a ^ 2 * F2 X) := by
  have r := res_step a0 a1 h s0 s1
  have e : ((1 + s • X)⁻¹ * X).trace - (X.trace - s * (X ^ 2).trace + s ^ 2 * (X ^ 3).trace) =
      -(s ^ 3 * (((1 + s • X)⁻¹ * (X * X)) * (X * X)).trace) := by
    have e2 : X ^ 2 = X * X := pow_two X
    have e3 : X ^ 3 = X * (X * X) := by rw [pow_succ', e2]
    have t1 := congrArg Matrix.trace (r X)
    have t2 := congrArg Matrix.trace (r (X * X))
    have t3 := congrArg Matrix.trace (r (X * (X * X)))
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at t1 t2 t3
    have a4 : (1 + s • X)⁻¹ * (X * X) * (X * X) = (1 + s • X)⁻¹ * (X * (X * (X * X))) := by simp only [Matrix.mul_assoc]
    rw [e2, e3, a4, t1, t2, t3]; ring
  have s3 : 0 ≤ s ^ 3 := by positivity
  rw [e, abs_neg, abs_mul, abs_of_nonneg s3]
  have f2 : F2 (X * X) ≤ a ^ 2 * F2 X := F2_mul h X
  have F0 : 0 ≤ a ^ 2 * F2 X := mul_nonneg (sq_nonneg _) (F2_nonneg X)
  have b : |(((1 + s • X)⁻¹ * (X * X)) * (X * X)).trace| ≤ 2 * (a ^ 2 * F2 X) :=
    trace_le (by linarith) ((F2_res a0 a1 h s0 s1 (X * X)).trans (mul_le_mul_of_nonneg_left f2 (by norm_num))) f2 (le_of_eq (by ring))
  calc _ ≤ s ^ 3 * (2 * (a ^ 2 * F2 X)) := mul_le_mul_of_nonneg_left b s3
    _ = _ := by ring

/-- The derivative of the determinant. -/
theorem deriv_det : HasDerivAt (fun u : ℝ => (1 + u • X).det) ((1 + s • X).det * ((1 + s • X)⁻¹ * X).trace) s := by
  set M := (1 + s • X)⁻¹ * X with hM
  have e : ∀ u : ℝ, (1 + u • X).det = (1 + s • X).det * (1 + (Polynomial.X : ℝ[X]) • M.map C).det.eval (u - s) := by
    intro u
    have p : (1 + (Polynomial.X : ℝ[X]) • M.map C).det.eval (u - s) = (1 + (u - s) • M).det := by
      rw [← coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, coe_evalRingHom,
        smul_eq_mul, eval_add, eval_mul, eval_X, eval_C]
      split_ifs <;> simp
    rw [p, ← Matrix.det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hM, ← Matrix.mul_assoc, mul_inv a0 a1 h s0 s1, Matrix.one_mul, sub_smul]
    abel
  have d := (1 + (Polynomial.X : ℝ[X]) • M.map C).det.hasDerivAt (s - s)
  have d0 : (derivative (1 + (Polynomial.X : ℝ[X]) • M.map C).det).eval (s - s) = M.trace := by
    rw [sub_self]; exact Matrix.derivative_det_one_add_X_smul M
  rw [d0] at d
  have c := (HasDerivAt.comp_sub_const s s d).const_mul (1 + s • X).det
  refine c.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  exact e u

theorem deriv_log : HasDerivAt (fun u : ℝ => Real.log (1 + u • X).det) ((1 + s • X)⁻¹ * X).trace s := by
  have d := (deriv_det a0 a1 h s0 s1).log (det_ne a0 a1 h s0 s1)
  rwa [mul_div_cancel_left₀ _ (det_ne a0 a1 h s0 s1)] at d

end Resolvent

/-- Two functions whose derivatives differ by at most the derivative of a third one. -/
theorem compare {φ p q φ' p' q' : ℝ → ℝ} (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s) (h2 : ∀ s, HasDerivAt p (p' s) s)
    (h3 : ∀ s, HasDerivAt q (q' s) s) (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ' s - p' s| ≤ q' s) :
    |φ 1 - φ 0 - (p 1 - p 0)| ≤ q 1 - q 0 := by
  have mono : ∀ (f f' : ℝ → ℝ), (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s) → (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' s) → f 0 ≤ f 1 := by
    intro f f' d nn
    have m : MonotoneOn f (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun s hs => (d s hs).continuousAt.continuousWithinAt)
        (fun s hs => ?_) fun s hs => ?_
      · exact (d s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · rw [(d s (interior_subset hs)).deriv]; exact nn s (interior_subset hs)
    exact m (by simp) (by simp) zero_le_one
  have a := mono (fun s => φ s - p s + q s) (fun s => φ' s - p' s + q' s) (fun s hs => ((h1 s hs).sub (h2 s)).add (h3 s))
    fun s hs => by have := (abs_le.1 (h s hs)).1; linarith
  have b := mono (fun s => q s - (φ s - p s)) (fun s => q' s - (φ' s - p' s)) (fun s hs => (h3 s).sub ((h1 s hs).sub (h2 s)))
    fun s hs => by have := (abs_le.1 (h s hs)).2; linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem logDet : LogDet := by
  intro n X a a0 a1 h
  have h : Op X a := h
  have ds : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => Real.log (1 + u • X).det) ((1 + s • X)⁻¹ * X).trace s :=
    fun s hs => deriv_log a0 a1 h hs.1 hs.2
  have e1 : (1 + (1 : ℝ) • X).det = (1 + X).det := by rw [one_smul]
  have e0 : (1 + (0 : ℝ) • X).det = 1 := by rw [zero_smul, add_zero, Matrix.det_one]
  refine ⟨?_, ?_, ?_⟩
  · -- the determinant does not vanish between `0` and `1`
    by_contra q
    have c : ContinuousOn (fun u : ℝ => (1 + u • X).det) (Set.Icc 0 1) := fun s hs =>
      (deriv_det a0 a1 h hs.1 hs.2).continuousAt.continuousWithinAt
    have iv := intermediate_value_Icc' zero_le_one c
    obtain ⟨s, hs, z⟩ := iv (show (0 : ℝ) ∈ _ from ⟨by simpa only [e1] using not_lt.1 q, by simp only [e0]; exact zero_le_one⟩)
    exact det_ne a0 a1 h hs.1 hs.2 z
  · have t := compare (p := fun s => s * X.trace) (p' := fun _ => X.trace) (q := fun s => s ^ 2 * F2 X) (q' := fun s => 2 * s * F2 X) ds
      (fun s => by simpa using (hasDerivAt_id s).mul_const X.trace) (fun s => by simpa using (hasDerivAt_pow 2 s).mul_const (F2 X))
      fun s hs => trace_one a0 a1 h hs.1 hs.2
    simp only [e1, e0, Real.log_one] at t
    have e : ∀ x y : ℝ, x - 0 - (1 * y - 0 * y) = x - y := fun x y => by ring
    rw [e] at t
    refine t.trans (le_of_eq ?_)
    unfold F2; ring
  · have t := compare (p := fun s => s * X.trace - s ^ 2 * ((X ^ 2).trace / 2) + s ^ 3 * ((X ^ 3).trace / 3))
      (p' := fun s => X.trace - s * (X ^ 2).trace + s ^ 2 * (X ^ 3).trace) (q := fun s => s ^ 4 * (a ^ 2 * F2 X / 2))
      (q' := fun s => 2 * s ^ 3 * (a ^ 2 * F2 X)) ds
      (fun s => by
        have d1 : HasDerivAt (fun s : ℝ => s * X.trace) X.trace s := by simpa using (hasDerivAt_id s).mul_const X.trace
        have d2 := (hasDerivAt_pow 2 s).mul_const ((X ^ 2).trace / 2)
        have d3 := (hasDerivAt_pow 3 s).mul_const ((X ^ 3).trace / 3)
        refine ((d1.sub d2).add d3).congr_deriv ?_
        push_cast; ring)
      (fun s => by
        refine ((hasDerivAt_pow 4 s).mul_const (a ^ 2 * F2 X / 2)).congr_deriv ?_
        push_cast; ring)
      fun s hs => trace_three a0 a1 h hs.1 hs.2
    simp only [e1, e0, Real.log_one] at t
    have F0 : 0 ≤ a ^ 2 * F2 X := mul_nonneg (sq_nonneg _) (F2_nonneg X)
    have e : Real.log (1 + X).det - 0 - (1 * X.trace - 1 ^ 2 * ((X ^ 2).trace / 2) + 1 ^ 3 * ((X ^ 3).trace / 3) -
        (0 * X.trace - 0 ^ 2 * ((X ^ 2).trace / 2) + 0 ^ 3 * ((X ^ 3).trace / 3))) =
        Real.log (1 + X).det - (X.trace - (X ^ 2).trace / 2 + (X ^ 3).trace / 3) := by ring
    rw [e] at t
    refine t.trans ?_
    change _ ≤ a ^ 2 * F2 X
    linarith

end HamRows.Det
