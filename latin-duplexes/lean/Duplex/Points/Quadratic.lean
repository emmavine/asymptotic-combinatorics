module

public import Duplex.Gains.Statements
public import NearTransversals.Chord

@[expose] public section

/-!
# Real symmetric matrices on complex vectors

A bound of the quadratic form on real vectors gives the bound of the complex quadratic form, without conjugation, and the
bound of the operator norm.
-/

namespace Duplex.Points
open Finset Duplex.Pairs
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {σ : Type} [Fintype σ] {M : Matrix σ σ ℝ} {q : ℝ}

/-- The bilinear form of a matrix. -/
def bil (M : Matrix σ σ ℝ) (x y : σ → ℝ) : ℝ := ∑ v, ∑ w, M v w * (x v * y w)

lemma bil_symm (hM : M.IsSymm) (x y : σ → ℝ) : bil M x y = bil M y x := by
  rw [bil, sum_comm, bil]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [hM.apply]; ring

lemma bil_add (x y z : σ → ℝ) : bil M x (fun v => y v + z v) = bil M x y + bil M x z := by
  simp only [bil, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring

lemma bil_le (hM : M.IsSymm) (h : ∀ y : σ → ℝ, |bil M y y| ≤ q * ∑ v, y v ^ 2) (x y : σ → ℝ) :
    2 * bil M x y ≤ q * (∑ v, x v ^ 2 + ∑ v, y v ^ 2) := by
  have h1 := (abs_le.mp (h fun v => x v + y v)).2
  have h2 := (abs_le.mp (h fun v => x v + -y v)).1
  have e1 : bil M (fun v => x v + y v) (fun v => x v + y v) = bil M x x + 2 * bil M x y + bil M y y := by
    rw [bil_add, bil_symm hM _ x, bil_symm hM _ y, bil_add, bil_add, bil_symm hM y x]; ring
  have e2 : bil M (fun v => x v + -y v) (fun v => x v + -y v) = bil M x x - 2 * bil M x y + bil M y y := by
    have n : ∀ a : σ → ℝ, bil M a (fun v => -y v) = -bil M a y := fun a => by
      simp only [bil, ← sum_neg_distrib]
      exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
    rw [bil_add, n, bil_symm hM _ x, bil_symm hM _ y, bil_add, bil_add, n, n, bil_symm hM y x]; ring
  have s : ∑ v, (x v + y v) ^ 2 + ∑ v, (x v + -y v) ^ 2 = 2 * (∑ v, x v ^ 2 + ∑ v, y v ^ 2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun v _ => by ring
  rw [e1] at h1
  rw [e2] at h2
  have := congrArg (q * ·) s
  simp only [mul_add] at this ⊢
  linarith

/-- The operator norm on real vectors. -/
theorem sq_mulVec_le (hM : M.IsSymm) (hq : 0 ≤ q) (h : ∀ y : σ → ℝ, |bil M y y| ≤ q * ∑ v, y v ^ 2) (x : σ → ℝ) :
    ∑ v, (∑ w, M v w * x w) ^ 2 ≤ q ^ 2 * ∑ v, x v ^ 2 := by
  set z : σ → ℝ := fun v => ∑ w, M v w * x w with hz
  have e : ∀ t : ℝ, bil M x (fun v => t * z v) = t * ∑ v, z v ^ 2 := by
    intro t
    rw [bil_symm hM, bil, mul_sum univ (fun v => z v ^ 2) t]
    refine sum_congr rfl fun v _ => ?_
    calc _ = t * z v * ∑ w, M v w * x w := by rw [mul_sum univ _ (t * z v)]; exact sum_congr rfl fun w _ => by ring
      _ = _ := by rw [sq, mul_assoc]
  have k : ∀ t : ℝ, 2 * (t * ∑ v, z v ^ 2) ≤ q * (∑ v, x v ^ 2 + t ^ 2 * ∑ v, z v ^ 2) := by
    intro t
    have := bil_le hM h x fun v => t * z v
    rw [e] at this
    simpa only [mul_pow, ← mul_sum] using this
  rcases hq.eq_or_lt with rfl | hq'
  · have := k 1; linarith
  · have := k q⁻¹
    have hi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq'.ne'
    have h3 := mul_le_mul_of_nonneg_left this hq
    have h4 : q * (2 * (q⁻¹ * ∑ v, z v ^ 2)) = 2 * ∑ v, z v ^ 2 := by linear_combination 2 * (∑ v, z v ^ 2) * hi
    have h5 : q * (q * (∑ v, x v ^ 2 + q⁻¹ ^ 2 * ∑ v, z v ^ 2)) = q ^ 2 * ∑ v, x v ^ 2 + ∑ v, z v ^ 2 := by
      linear_combination (q * q⁻¹ + 1) * (∑ v, z v ^ 2) * hi
    rw [h4, h5] at h3
    linarith

lemma mass_split (x : σ → ℂ) : mass x = ∑ v, (x v).re ^ 2 + ∑ v, (x v).im ^ 2 := by
  rw [mass, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- The operator norm on complex vectors. -/
theorem small_of_form (hM : M.IsSymm) (hq : 0 ≤ q) (h : ∀ y : σ → ℝ, |bil M y y| ≤ q * ∑ v, y v ^ 2) :
    Small q (M.map fun r => (r : ℂ)) := by
  intro x
  have e1 : ∀ v, (((M.map fun r => (r : ℂ)).mulVec x) v).re = ∑ w, M v w * (x w).re := fun v => by
    simp [Matrix.mulVec, dotProduct]
  have e2 : ∀ v, (((M.map fun r => (r : ℂ)).mulVec x) v).im = ∑ w, M v w * (x w).im := fun v => by
    simp [Matrix.mulVec, dotProduct]
  rw [mass_split, mass_split]
  simp only [e1, e2]
  have := sq_mulVec_le hM hq h fun v => (x v).re
  have := sq_mulVec_le hM hq h fun v => (x v).im
  linarith

/-- The quadratic form without conjugation. -/
theorem form_le (hM : M.IsSymm) (h : ∀ y : σ → ℝ, |bil M y y| ≤ q * ∑ v, y v ^ 2) (x : σ → ℂ) :
    ‖∑ v, ∑ w, (M v w : ℂ) * (x v * x w)‖ ≤ q * mass x := by
  set S := ∑ v, ∑ w, (M v w : ℂ) * (x v * x w) with hS
  obtain ⟨z, hz, he⟩ := NearTransversals.Geometry.align S
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  have hy1 : ‖y‖ = 1 := by
    have : ‖y‖ ^ 2 = 1 := by rw [← norm_pow, hy, hz]
    nlinarith [norm_nonneg y]
  have e : (‖S‖ : ℂ) = ∑ v, ∑ w, (M v w : ℂ) * ((y * x v) * (y * x w)) := by
    rw [← he, ← hy, hS, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
  have r : ‖S‖ = bil M (fun v => (y * x v).re) (fun v => (y * x v).re) - bil M (fun v => (y * x v).im) (fun v => (y * x v).im) := by
    have := congrArg Complex.re e
    rw [Complex.ofReal_re] at this
    rw [this, Complex.re_sum, bil, bil, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [Complex.re_ofReal_mul, Complex.mul_re]; ring
  have mm : mass x = ∑ v, (y * x v).re ^ 2 + ∑ v, (y * x v).im ^ 2 := by
    rw [← mass_split]; exact sum_congr rfl fun v _ => by rw [norm_mul, hy1, one_mul]
  rw [r, mm]
  have h1 := (abs_le.mp (h fun v => (y * x v).re)).2
  have h2 := (abs_le.mp (h fun v => (y * x v).im)).1
  linarith

end

end Duplex.Points
