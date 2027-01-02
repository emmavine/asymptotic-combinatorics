module

public import Duplex.Signs.Twins

@[expose] public section

/-!
# Signs on the copies of a cell

`paint η s μ e = μ e (1 + η s e ε ε ε)`. The pair densities do not change, the energy grows by at most `η² energy μ`,
and the regularity conditions are kept.
-/

namespace Duplex.Signs
open Finset Function Duplex
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ}

/-- Square mean of a function on one part. -/
def size (v : Fin m → ℂ) : ℝ := √((∑ a, ‖v a‖ ^ 2) / m)

theorem size_nonneg (v : Fin m → ℂ) : 0 ≤ size v := Real.sqrt_nonneg _

theorem size_sq (v : Fin m → ℂ) : size v ^ 2 = (∑ a, ‖v a‖ ^ 2) / m :=
  Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))

/-- The cubic bound for functions of any norm. -/
theorem cubic_le {μ : Triple m → ℝ} {C : ℝ} (hm : 0 < m) (h : ∀ u, Unit u → ‖cubic μ u‖ ≤ C) (v : Vect m) :
    ‖cubic μ v‖ ≤ C * ∏ i, size (v i) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases h0 : ∃ i, size (v i) = 0
  · obtain ⟨i, hi⟩ := h0
    have h1 := size_sq (v i)
    rw [hi, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff, or_iff_left hm'.ne',
      sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h1
    have hv : ∀ a, v i a = 0 := fun a => by simpa using h1 a (mem_univ a)
    rw [prod_eq_zero (mem_univ i) hi, mul_zero, cubic, sum_eq_zero, norm_zero]
    intro e _
    rw [prod_eq_zero (mem_univ i) (hv _), mul_zero]
  · push Not at h0
    have hs : ∀ i, 0 < size (v i) := fun i => (size_nonneg _).lt_of_ne' (h0 i)
    have key := h (fun i a => v i a / (size (v i) : ℂ)) (by
      intro i
      have h1 := size_sq (v i)
      rw [eq_div_iff hm'.ne'] at h1
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs i), div_pow]
      rw [← sum_div, ← h1, mul_div_cancel_left₀ _ (pow_pos (hs i) 2).ne'])
    have hc : cubic μ v = (∏ i, (size (v i) : ℂ)) * cubic μ (fun i a => v i a / (size (v i) : ℂ)) := by
      rw [cubic, cubic, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      have : ∏ i, v i (e i) = (∏ i, (size (v i) : ℂ)) * ∏ i, v i (e i) / (size (v i) : ℂ) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by
          rw [mul_div_cancel₀]; exact_mod_cast (hs i).ne'
      rw [this]; ring
    have hn : ‖∏ i, (size (v i) : ℂ)‖ = ∏ i, size (v i) := by
      rw [norm_prod]
      exact prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs i)]
    rw [hc, norm_mul, hn, mul_comm]
    exact mul_le_mul_of_nonneg_right key (prod_nonneg fun i _ => size_nonneg _)

/-- A weight dominated by `μ` has the bound of `μ`. -/
theorem cubic_le_of_abs {μ W : Triple m → ℝ} {C : ℝ} (hm : 0 < m) (h : ∀ u, Unit u → ‖cubic μ u‖ ≤ C)
    (hW : ∀ e, |W e| ≤ μ e) (v : Vect m) : ‖cubic W v‖ ≤ C * ∏ i, size (v i) := by
  have h1 := cubic_le hm h fun i a => ((‖v i a‖ : ℝ) : ℂ)
  have h2 : ∀ i, size (fun a => ((‖v i a‖ : ℝ) : ℂ)) = size (v i) := fun i => by simp [size]
  simp only [h2] at h1
  refine le_trans ?_ h1
  have h3 : cubic μ (fun i a => ((‖v i a‖ : ℝ) : ℂ)) = ((∑ e, μ e * ∏ i, ‖v i (e i)‖ : ℝ) : ℂ) := by
    rw [cubic]; push_cast; rfl
  rw [h3, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  rw [norm_mul, Complex.norm_real, norm_prod, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hW e) (prod_nonneg fun _ _ => norm_nonneg _)

variable (T : Twins m)

def signs (e : Triple m) : ℝ := ∏ i, T.sign i (e i)

theorem signs_flip (i : Fin 3) (e : Triple m) : signs T (T.flip i e) = -signs T e := by
  rw [signs, signs, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => T.sign j (e j)) (mem_univ i),
    T.flip_same, T.sign_twin, prod_congr rfl fun j hj => by rw [T.flip_other (ne_of_mem_erase hj)]]
  ring

theorem signs_abs (e : Triple m) : |signs T e| ≤ 1 := by
  rw [signs, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => T.sign_abs i _

def paint (η : ℝ) (s : Triple m → ℝ) (μ : Triple m → ℝ) (e : Triple m) : ℝ := μ e * (1 + η * (s e * signs T e))

/-- The data of a painting. -/
structure Colored (η : ℝ) (s μ : Triple m → ℝ) : Prop where
  flat : T.Flat μ
  colors : T.Flat s
  sign : ∀ e, s e = 1 ∨ s e = -1
  nonneg : 0 ≤ η
  small : η ≤ 1 / 4
  weight : ∀ e, 0 ≤ μ e

variable {T} {η : ℝ} {s μ : Triple m → ℝ}

theorem Colored.plain (h : Colored T η s μ) : Colored T 0 s μ :=
  ⟨h.flat, h.colors, h.sign, le_rfl, by norm_num, h.weight⟩

theorem paint_zero (s μ : Triple m → ℝ) : paint T 0 s μ = μ := by funext e; simp [paint]

namespace Colored
variable (h : Colored T η s μ)
include h

theorem factor_abs (e : Triple m) : |η * (s e * signs T e)| ≤ 1 / 4 := by
  have h1 : |s e| = 1 := by rcases h.sign e with h | h <;> simp [h]
  rw [abs_mul, abs_mul, h1, one_mul, abs_of_nonneg h.nonneg]
  nlinarith [signs_abs T e, h.nonneg, h.small, abs_nonneg (signs T e)]

theorem lower (e : Triple m) : 3 / 4 * μ e ≤ paint T η s μ e := by
  have := (abs_le.mp (h.factor_abs e)).1
  rw [paint]; nlinarith [h.weight e]

theorem support (e : Triple m) : paint T η s μ e ≠ 0 ↔ μ e ≠ 0 := by
  have := (abs_le.mp (h.factor_abs e)).1
  rw [paint, mul_ne_zero_iff, and_iff_left]
  linarith

/-- The signed part vanishes when two coordinates are fixed. -/
theorem pair_eq {i j : Fin 3} (hij : i ≠ j) : pair (paint T η s μ) i j = pair μ i j := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by revert i j; decide
  funext a b
  have h0 : ∑ e : Triple m, (if e i = a ∧ e j = b then μ e * (η * (s e * signs T e)) else 0) = 0 := by
    apply T.sum_zero k
    intro e
    rw [T.flip_other hki.symm, T.flip_other hkj.symm, h.flat, h.colors, signs_flip]
    split_ifs <;> ring
  rw [pair, pair, sum_filter, sum_filter]
  congr 1
  rw [← add_zero (∑ e : Triple m, if e i = a ∧ e j = b then μ e else 0), ← h0, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs
  · rw [paint]; ring
  · ring

theorem line_eq (i : Fin 3) (a : Fin m) :
    ∑ e : Triple m with e i = a, paint T η s μ e = ∑ e : Triple m with e i = a, μ e := by
  obtain ⟨k, hki⟩ : ∃ k : Fin 3, k ≠ i := by revert i; decide
  have h0 : ∑ e : Triple m, (if e i = a then μ e * (η * (s e * signs T e)) else 0) = 0 := by
    apply T.sum_zero k
    intro e
    rw [T.flip_other hki.symm, h.flat, h.colors, signs_flip]
    split_ifs <;> ring
  rw [sum_filter, sum_filter, ← add_zero (∑ e : Triple m, if e i = a then μ e else 0), ← h0, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs
  · rw [paint]; ring
  · ring

/-- `σ` grows by at most `η² σ`. -/
theorem energy_le : energy (paint T η s μ) ≤ (1 + η ^ 2) * energy μ := by
  have h0 : ∑ e : Triple m, μ e ^ 2 * (2 * η * (s e * signs T e)) = 0 := by
    apply T.sum_zero 0
    intro e
    rw [h.flat, h.colors, signs_flip]; ring
  have h1 : ∀ e, paint T η s μ e ^ 2 ≤ μ e ^ 2 * (2 * η * (s e * signs T e)) + (1 + η ^ 2) * μ e ^ 2 := by
    intro e
    have h2 : (s e * signs T e) ^ 2 ≤ 1 := by
      have : s e ^ 2 = 1 := by rcases h.sign e with h | h <;> simp [h]
      rw [mul_pow, this, one_mul, sq_le_one_iff_abs_le_one]
      exact signs_abs T e
    rw [paint]
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg (μ e)) (sq_nonneg η))]
  have h3 := sum_le_sum fun e (_ : e ∈ univ) => h1 e
  rw [sum_add_distrib, h0, zero_add, ← mul_sum] at h3
  rw [energy, energy]
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (m : ℝ))]

/-- The painted form is the form on the even parts plus `η` times the signed form on the odd parts. -/
theorem cubic_eq (u : Vect m) : cubic (paint T η s μ) u =
    cubic μ (fun i => T.even i (u i)) + η * cubic (fun e => μ e * s e) (fun i => T.odd i (u i)) := by
  have h1 := T.form_even h.flat u
  have h2 := T.form_even (W := fun e => μ e * s e) (fun i e => by
    change μ _ * s _ = μ _ * s _
    rw [h.flat, h.colors])
    (fun i x => T.sign i x * u i x)
  have h3 : cubic (fun e => μ e * s e) (fun i => T.odd i (u i)) =
      ∑ e, ((μ e * s e : ℝ) : ℂ) * ∏ i, ((T.sign i (e i) : ℂ) * u i (e i)) := h2.symm
  rw [h3, cubic, cubic, ← h1, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [paint, prod_mul_distrib, signs]
  push_cast; ring

theorem signed_abs (e : Triple m) : |μ e * s e| ≤ μ e := by
  have h1 : |s e| = 1 := by rcases h.sign e with h | h <;> simp [h]
  rw [abs_mul, h1, mul_one, abs_of_nonneg (h.weight e)]

theorem size_split {u : Vect m} (hm : 0 < m) (hu : Unit u) (i : Fin 3) :
    size (T.even i (u i)) ^ 2 + size (T.odd i (u i)) ^ 2 = 1 := by
  rw [size_sq, size_sq, ← add_div, T.norm_split, hu i, div_self (Nat.cast_pos.mpr hm).ne']

theorem norm_le (hm : 0 < m) (hn : ∀ u, Unit u → ‖cubic μ u‖ ≤ 5 / 2) {u : Vect m} (hu : Unit u) :
    ‖cubic (paint T η s μ) u‖ ≤ 5 / 2 := by
  have h1 := cubic_le hm hn fun i => T.even i (u i)
  have h2 := cubic_le_of_abs hm hn h.signed_abs fun i => T.odd i (u i)
  rw [Fin.prod_univ_three] at h1 h2
  have a0 := h.size_split hm hu 0
  have a1 := h.size_split hm hu 1
  have a2 := h.size_split hm hu 2
  have e0 := size_nonneg (T.even 0 (u 0)); have e1 := size_nonneg (T.even 1 (u 1)); have e2 := size_nonneg (T.even 2 (u 2))
  have o0 := size_nonneg (T.odd 0 (u 0)); have o1 := size_nonneg (T.odd 1 (u 1)); have o2 := size_nonneg (T.odd 2 (u 2))
  set p0 := size (T.even 0 (u 0)); set p1 := size (T.even 1 (u 1)); set p2 := size (T.even 2 (u 2))
  set q0 := size (T.odd 0 (u 0)); set q1 := size (T.odd 1 (u 1)); set q2 := size (T.odd 2 (u 2))
  have hp2 : p2 ≤ 1 := by nlinarith
  have hq2 : q2 ≤ 1 := by nlinarith
  have hp : p0 * p1 * p2 ≤ p0 * p1 := mul_le_of_le_one_right (mul_nonneg e0 e1) hp2
  have hq : q0 * q1 * q2 ≤ q0 * q1 := mul_le_of_le_one_right (mul_nonneg o0 o1) hq2
  have hs : p0 * p1 + q0 * q1 ≤ 1 := by nlinarith [sq_nonneg (p0 - p1), sq_nonneg (q0 - q1)]
  rw [h.cubic_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.nonneg]
  have h3 : η * ‖cubic (fun e => μ e * s e) (fun i => T.odd i (u i))‖ ≤ 1 * (5 / 2 * (q0 * q1 * q2)) :=
    mul_le_mul (by linarith [h.small]) h2 (norm_nonneg _) zero_le_one
  linarith

theorem regular (hm : 0 < m) {g J : ℝ} (hr : Regular g J μ) : Regular g J (paint T η s μ) where
  nonneg e := by linarith [h.lower e, h.weight e]
  uniform i a := by rw [h.line_eq, hr.uniform]
  bounded i j hij a b := by rw [h.pair_eq hij]; exact hr.bounded i j hij a b
  close i j hij := by rw [h.pair_eq hij]; exact hr.close i j hij
  gap y := by
    have : ∀ i, ∑ j ∈ univ.erase i, ∑ a, ∑ b, (pair (paint T η s μ) i j a b - 1) / m * (y i a * y j b) =
        ∑ j ∈ univ.erase i, ∑ a, ∑ b, (pair μ i j a b - 1) / m * (y i a * y j b) := fun i =>
      sum_congr rfl fun j hj => by rw [h.pair_eq (ne_of_mem_erase hj).symm]
    simp only [this]
    exact hr.gap y
  norm u hu := h.norm_le hm hr.norm hu

end Colored

/-- The energy of a regular law is at most `1 + 0.51²`. -/
theorem energy_regular (hm : 0 < m) {g J : ℝ} (h : Regular g J μ) : energy μ ≤ 1 + 0.51 ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : ∀ a b, (m : ℝ) ^ 4 * ∑ e : Triple m with e 0 = a ∧ e 1 = b, μ e ^ 2 ≤ pair μ 0 1 a b ^ 2 := by
    intro a b
    rw [pair, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg fun e _ => h.nonneg e) (by positivity)
  have hfib : ∀ F : Triple m → ℝ, ∑ a, ∑ b, ∑ e : Triple m with e 0 = a ∧ e 1 = b, F e = ∑ e, F e := by
    intro F
    rw [← Fintype.sum_prod_type', ← sum_fiberwise univ (fun e : Triple m => (e 0, e 1)) F]
    exact sum_congr rfl fun x _ => by simp [Prod.ext_iff]
  have h2 := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => h1 a b
  simp only [← mul_sum] at h2
  rw [hfib] at h2
  have h3 := h.close 0 1 (by decide)
  have h4 : ∑ a, ∑ b, pair μ 0 1 a b = (m : ℝ) ^ 2 := by
    simp only [pair, ← mul_sum]
    rw [hfib, ← sum_fiberwise univ (fun e : Triple m => e 0) μ]
    simp [h.uniform, hm'.ne']
  have h5 : ∑ a, ∑ b, (pair μ 0 1 a b - 1) ^ 2 = ∑ a, ∑ b, pair μ 0 1 a b ^ 2 - (m : ℝ) ^ 2 := by
    have : ∀ a b, (pair μ 0 1 a b - 1) ^ 2 = pair μ 0 1 a b ^ 2 - 2 * pair μ 0 1 a b + 1 := fun a b => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h4]
    simp; ring
  rw [h5] at h3
  have h6 : (m : ℝ) ^ 2 * energy μ ≤ (m : ℝ) ^ 2 * (1 + 0.51 ^ 2) := by
    rw [energy]; nlinarith
  exact le_of_mul_le_mul_left h6 (by positivity)

end

end Duplex.Signs
