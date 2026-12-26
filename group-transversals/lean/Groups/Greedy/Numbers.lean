module

public import Groups.Greedy.Count
public import Groups.Labels.Asym

/-!
# The numerical part of the greedy procedure
-/

@[expose] public section

namespace Groups.Grd

open Finset Filter

theorem log_fact (N : ℕ) : Real.log (N.factorial : ℝ) ≤ (N + 1) * Real.log (N + 1) - N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have a : (0 : ℝ) < N + 1 := by positivity
    have b : (0 : ℝ) < N + 2 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul a.ne' (by positivity)]
    have c := Real.one_sub_inv_le_log_of_pos (div_pos b a)
    rw [Real.log_div b.ne' a.ne', inv_div] at c
    have d : ((N : ℝ) + 2) * (1 - (N + 1) / (N + 2)) = 1 := by field_simp; ring
    have e := mul_le_mul_of_nonneg_left c b.le
    rw [d] at e
    have f : (N : ℝ) + 1 + 1 = N + 2 := by ring
    rw [f]
    linarith

theorem sum_log {η : ℝ} (η0 : 0 ≤ η) {N : ℕ} (hN : ∀ j ≤ N, 0 < pj η j) :
    η * ∑ j ∈ range N, Real.log (pj η j)⁻¹ ≤ 1 := by
  have key : ∀ M ≤ N, η * ∑ j ∈ range M, Real.log (pj η j)⁻¹ ≤ 1 - (pj η M - pj η M * Real.log (pj η M)) := by
    intro M
    induction M with
    | zero => intro _; simp [pj]
    | succ M ih =>
      intro hM
      have p0 := hN M (by omega)
      have p1 := hN (M + 1) hM
      have i := ih (by omega)
      rw [sum_range_succ, mul_add, Real.log_inv]
      have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos p0 p1)) p1.le
      rw [Real.log_div p0.ne' p1.ne'] at a
      have b : pj η (M + 1) * (pj η M / pj η (M + 1) - 1) = pj η M - pj η (M + 1) := by field_simp
      rw [b] at a
      have c : pj η (M + 1) = pj η M - η := pj_step M
      have d : pj η (M + 1) * (Real.log (pj η M) - Real.log (pj η (M + 1))) =
          (pj η M - η) * Real.log (pj η M) - pj η (M + 1) * Real.log (pj η (M + 1)) := by rw [← c]; ring
      rw [d] at a
      linarith
  refine (key N le_rfl).trans ?_
  have p := hN N le_rfl
  have q : pj η N ≤ 1 := by unfold pj; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) η0]
  have := mul_nonneg p.le (neg_nonneg.2 (Real.log_nonpos p.le q))
  linarith

/-- The logarithm of the bound of the probability of one result. -/
theorem log_bound {ν Λ θ β η ω : ℝ} {N ℓ : ℕ} (ν0 : 0 < ν) (hΛ : Λ = Real.log ν / 2) (Λ1 : 1 ≤ Λ) (β0 : 0 < β) (βθ : β ≤ θ)
    (θ1 : θ ≤ 1) (βν : 1 ≤ β * ν) (hη : η = 1 / ((1 + β) * ν)) (ω0 : 0 < ω) (hω : Real.log ω ≤ θ - Λ)
    (hN : (N : ℝ) * η ≤ 1) (hp : ∀ j ≤ N, 0 < pj η j) (hℓ : ν * (1 - 3 * θ) ≤ ℓ) :
    Real.log ((η * ω) ^ ℓ * (N.factorial : ℝ) * ∏ j ∈ range N, ((pj η j)⁻¹) ^ 4) ≤
      -(ν * (Λ - 3)) + 25 * θ * ν * Λ - Real.log 2 := by
  have θ0 : 0 < θ := β0.trans_le βθ
  have β1 : β ≤ 1 := βθ.trans θ1
  have η0 : 0 < η := by rw [hη]; positivity
  have fac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have pr0 : ∀ j ∈ range N, (0 : ℝ) < ((pj η j)⁻¹) ^ 4 := fun j hj => pow_pos (inv_pos.2 (hp j (mem_range.1 hj).le)) 4
  rw [Real.log_mul (by positivity) (prod_pos pr0).ne', Real.log_mul (by positivity) fac.ne', Real.log_pow,
    Real.log_mul η0.ne' ω0.ne', Real.log_prod fun j hj => (pr0 j hj).ne']
  have lη : Real.log η ≤ -(2 * Λ) := by
    rw [hη, one_div, Real.log_inv, Real.log_mul (by positivity) ν0.ne', hΛ]
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + β)]
  -- the selected edges
  have t1 : (ℓ : ℝ) * (Real.log η + Real.log ω) ≤ -(3 * ν * Λ) + ν * θ + 9 * ν * θ * Λ := by
    have a : (ℓ : ℝ) * (Real.log η + Real.log ω) ≤ ℓ * (θ - 3 * Λ) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have b : (ℓ : ℝ) * (θ - 3 * Λ) ≤ ν * (1 - 3 * θ) * (θ - 3 * Λ) := mul_le_mul_of_nonpos_right hℓ (by linarith)
    have c : 0 ≤ ν * θ * θ := by positivity
    nlinarith
  -- the factorial
  have NM : (N : ℝ) ≤ (1 + β) * ν := by
    rw [hη, mul_one_div, div_le_one (by positivity)] at hN; exact hN
  have t2 : Real.log (N.factorial : ℝ) ≤ (1 + β) * ν * (2 * Λ + 2 * β - 1) + 2 * Λ + 2 * β := by
    refine (log_fact N).trans ?_
    have l : Real.log ((N : ℝ) + 1) ≤ 2 * Λ + 2 * β := by
      have a : (N : ℝ) + 1 ≤ (1 + 2 * β) * ν := by linarith
      refine (Real.log_le_log (by positivity) a).trans ?_
      rw [Real.log_mul (by positivity) ν0.ne', hΛ]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * β)]
    have a : ((N : ℝ) + 1) * Real.log (N + 1) ≤ (N + 1) * (2 * Λ + 2 * β) := mul_le_mul_of_nonneg_left l (by positivity)
    have b : (N : ℝ) * (2 * Λ + 2 * β - 1) ≤ (1 + β) * ν * (2 * Λ + 2 * β - 1) :=
      mul_le_mul_of_nonneg_right NM (by linarith)
    linarith
  -- the product
  have t3 : ∑ j ∈ range N, Real.log (((pj η j)⁻¹) ^ 4) ≤ 4 * ((1 + β) * ν) := by
    have a := sum_log η0.le hp
    have b : ∑ j ∈ range N, Real.log (((pj η j)⁻¹) ^ 4) = 4 * ∑ j ∈ range N, Real.log (pj η j)⁻¹ := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [Real.log_pow]; norm_num
    rw [b]
    have c : ∑ j ∈ range N, Real.log (pj η j)⁻¹ ≤ (1 + β) * ν := by
      have e : (1 + β) * ν * η = 1 := by rw [hη]; field_simp
      have := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (1 + β) * ν)
      rw [← mul_assoc, e, one_mul, mul_one] at this; exact this
    linarith
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have θν : 1 ≤ θ * ν := βν.trans (mul_le_mul_of_nonneg_right βθ ν0.le)
  have βν' : β * ν ≤ θ * ν := mul_le_mul_of_nonneg_right βθ ν0.le
  have u1 : β * ν * Λ ≤ θ * ν * Λ := mul_le_mul_of_nonneg_right βν' (by linarith)
  have u2 : β * ν * β ≤ θ * ν := (mul_le_of_le_one_right (by positivity) β1).trans βν'
  have u3 : θ * ν ≤ θ * ν * Λ := le_mul_of_one_le_right (by positivity) Λ1
  have u4 : Λ ≤ θ * ν * Λ := le_mul_of_one_le_left (by linarith) θν
  have expand : (1 + β) * ν * (2 * Λ + 2 * β - 1) + 4 * ((1 + β) * ν) =
      2 * ν * Λ + 3 * ν + 2 * (β * ν * Λ) + 5 * (β * ν) + 2 * (β * ν * β) := by ring
  linarith

end Groups.Grd
