module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The maximum of a quadratic form

For a symmetric linear map `T` on functions on a finite set, the form `∑ i, x i * T x i` has a maximum on the unit sphere. Each
function at which the maximum is attained satisfies the eigenvalue equation.
-/

namespace Duplex.Weights
open Finset

variable {ι : Type*} [Fintype ι] {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {μ : ℝ}

theorem eq_zero_of_forall {a b : ℝ} (h : ∀ t : ℝ, a * t + b * t ^ 2 ≤ 0) : a = 0 := by
  by_contra ha
  have h1 := h (a / (|b| + 1))
  have h2 : 0 < |b| + 1 := by positivity
  have h3 : a * (a / (|b| + 1)) + b * (a / (|b| + 1)) ^ 2 = a ^ 2 * (|b| + 1 + b) / (|b| + 1) ^ 2 := by field_simp
  have h4 : 0 < |b| + 1 + b := by linarith [neg_abs_le b]
  have h5 : 0 < a ^ 2 * (|b| + 1 + b) / (|b| + 1) ^ 2 := by positivity
  linarith

/-- The eigenvalue equation at a maximum. -/
theorem stationary (hT : ∀ x y, ∑ i, x i * T y i = ∑ i, y i * T x i) (hμ : ∀ x, ∑ i, x i * T x i ≤ μ * ∑ i, x i ^ 2)
    {x : ι → ℝ} (hx : μ * ∑ i, x i ^ 2 ≤ ∑ i, x i * T x i) (i : ι) : T x i = μ * x i := by
  let y : ι → ℝ := T x - μ • x
  have h0 : ∀ i, y i = T x i - μ * x i := fun i => rfl
  have h1 : 2 * ∑ i, y i ^ 2 = 0 := by
    refine eq_zero_of_forall (b := ∑ i, y i * T y i - μ * ∑ i, y i ^ 2) fun t => ?_
    have h2 := hμ (x + t • y)
    have h3 : ∑ i, (x + t • y) i * T (x + t • y) i =
        ∑ i, x i * T x i + 2 * t * ∑ i, y i * T x i + t ^ 2 * ∑ i, y i * T y i := by
      have h4 : ∑ i, (x + t • y) i * T (x + t • y) i =
          ∑ i, x i * T x i + t * ∑ i, x i * T y i + t * ∑ i, y i * T x i + t ^ 2 * ∑ i, y i * T y i := by
        rw [map_add, map_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [h4, hT x y]
      ring
    have h5 : ∑ i, (x + t • y) i ^ 2 = ∑ i, x i ^ 2 + 2 * t * ∑ i, y i * x i + t ^ 2 * ∑ i, y i ^ 2 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have h6 : ∑ i, y i ^ 2 = ∑ i, y i * T x i - μ * ∑ i, y i * x i := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [h0]; ring
    rw [h3, h5] at h2
    rw [h6] at h2 ⊢
    linarith
  have h2 : y i ^ 2 = 0 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (by linarith) i (mem_univ i)
  have h3 := pow_eq_zero_iff two_ne_zero |>.mp h2
  rw [h0] at h3
  linarith

/-- The maximum exists. -/
theorem exists_top [Nonempty ι] (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : ∃ μ : ℝ, ∃ x : ι → ℝ, x ≠ 0 ∧
    (∀ y, ∑ i, y i * T y i ≤ μ * ∑ i, y i ^ 2) ∧ μ * ∑ i, x i ^ 2 ≤ ∑ i, x i * T x i := by
  classical
  let K : Set (ι → ℝ) := {x | ∑ i, x i ^ 2 = 1}
  have hK : IsCompact K := by
    refine (isCompact_Icc (a := fun _ : ι => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun x hx => ?_
    have h1 (i : ι) : x i ^ 2 ≤ 1 := (single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)).trans_eq hx
    exact ⟨fun i => by nlinarith [h1 i], fun i => by nlinarith [h1 i]⟩
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have hne : K.Nonempty := ⟨Pi.single (Classical.arbitrary ι) 1, by
    change ∑ i, (Pi.single (Classical.arbitrary ι) (1 : ℝ) : ι → ℝ) i ^ 2 = 1
    rw [sum_eq_single_of_mem _ (mem_univ (Classical.arbitrary ι)) fun j _ hj => by simp [Pi.single_eq_of_ne hj]]
    simp⟩
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (f := fun x => ∑ i, x i * T x i)
    (Continuous.continuousOn (by fun_prop))
  refine ⟨∑ i, x i * T x i, x, ?_, fun y => ?_, ?_⟩
  · rintro rfl
    simp [K] at hx
  · rcases (sum_nonneg fun i _ => sq_nonneg (y i) : 0 ≤ ∑ i, y i ^ 2).eq_or_lt with h1 | h1
    · have h2 : ∀ i, y i = 0 := fun i =>
        pow_eq_zero_iff two_ne_zero |>.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1.symm i (mem_univ i))
      simp [h2]
    · set s := ∑ i, y i ^ 2 with hs
      have h2 : (Real.sqrt s)⁻¹ • y ∈ K := by
        change ∑ i, ((Real.sqrt s)⁻¹ * y i) ^ 2 = 1
        simp only [mul_pow, ← mul_sum]
        rw [inv_pow, Real.sq_sqrt h1.le, ← hs, inv_mul_cancel₀ h1.ne']
      have h3 : ∑ i, ((Real.sqrt s)⁻¹ • y) i * T ((Real.sqrt s)⁻¹ • y) i = s⁻¹ * ∑ i, y i * T y i := by
        rw [map_smul, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          show (Real.sqrt s)⁻¹ * y i * ((Real.sqrt s)⁻¹ * T y i) = (Real.sqrt s)⁻¹ ^ 2 * (y i * T y i) by ring,
          inv_pow, Real.sq_sqrt h1.le]
      have h4 : ∑ i, ((Real.sqrt s)⁻¹ • y) i * T ((Real.sqrt s)⁻¹ • y) i ≤ ∑ i, x i * T x i := hmax h2
      rw [h3, inv_mul_le_iff₀ h1] at h4
      linarith
  · rw [show ∑ i, x i ^ 2 = 1 from hx, mul_one]

end Duplex.Weights
