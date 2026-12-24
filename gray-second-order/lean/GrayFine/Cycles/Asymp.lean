module

public import GrayFine.Defs

/-!
# Elementary asymptotic comparisons, and sums over subsets
-/

@[expose] public section

open Finset Filter

noncomputable section

namespace GrayFine.Cycles

/-- A power of `d` with a smaller exponent, times a power of `log d`, is smaller for large `d`. -/
lemma ev_log (k : ℕ) {a b : ℝ} (c : ℝ) (h : a < b) :
    ∀ᶠ d : ℕ in atTop, c * (d : ℝ) ^ a * Real.log d ^ k ≤ (d : ℝ) ^ b := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr h)).bound (c := (|c| + 1)⁻¹) (by positivity)
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (h1.and (eventually_ge_atTop 1))
  filter_upwards [h2] with d hd
  obtain ⟨hd, hd1⟩ := hd
  have h0 : (0 : ℝ) < d := by linarith
  have hl : 0 ≤ Real.log d := Real.log_nonneg hd1
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hd
  have h3 : (d : ℝ) ^ b = (d : ℝ) ^ a * (d : ℝ) ^ (b - a) := by rw [← Real.rpow_add h0]; congr 1; ring
  rw [h3]
  calc c * (d : ℝ) ^ a * Real.log d ^ k = (d : ℝ) ^ a * (Real.log d ^ k * c) := by ring
    _ ≤ (d : ℝ) ^ a * (Real.log d ^ k * (|c| + 1)) := by
      gcongr
      linarith [le_abs_self c]
    _ ≤ _ := by gcongr

lemma ev_const {a b : ℝ} (c : ℝ) (h : a < b) : ∀ᶠ d : ℕ in atTop, c * (d : ℝ) ^ a ≤ (d : ℝ) ^ b := by
  filter_upwards [ev_log 0 c h] with d hd
  simpa using hd

lemma ev_large (c : ℝ) {b : ℝ} (h : 0 < b) : ∀ᶠ d : ℕ in atTop, c ≤ (d : ℝ) ^ b := by
  filter_upwards [ev_const c h] with d hd
  simpa using hd

lemma ev_log_large (c : ℝ) : ∀ᶠ d : ℕ in atTop, c ≤ Real.log d :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

/-- Exponentials of powers beat powers. -/
lemma ev_exp {a c : ℝ} (b : ℝ) (h : 0 < a) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, Real.exp (-(c * (d : ℝ) ^ a)) ≤ (d : ℝ) ^ b := by
  filter_upwards [ev_log 1 (|b| / c) h, eventually_ge_atTop 1] with d hd hd1
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  rw [Real.rpow_def_of_pos h0 b]
  apply Real.exp_le_exp.mpr
  rw [Real.rpow_zero, mul_one, pow_one, div_mul_eq_mul_div, div_le_iff₀ hc] at hd
  have : -b * Real.log d ≤ |b| * Real.log d := mul_le_mul_of_nonneg_right (neg_le_abs b) hl
  nlinarith

/-! ### Sums over subsets -/

variable {ι : Type*} [DecidableEq ι]

/-- The sum over the subsets with `t` elements is at most the `t`-th power of the sum, divided by `t!`. -/
theorem sum_powersetCard (S : Finset ι) (w : ι → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a) (t : ℕ) :
    ∑ D ∈ S.powersetCard t, ∏ a ∈ D, w a ≤ (∑ a ∈ S, w a) ^ t / t.factorial := by
  induction S using Finset.induction_on generalizing t with
  | empty =>
    cases t with
    | zero => simp
    | succ t => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert x S hx ih =>
    have hS : ∀ a ∈ S, 0 ≤ w a := fun a ha => hw a (mem_insert_of_mem ha)
    have hx0 := hw x (mem_insert_self x S)
    have hs0 : 0 ≤ ∑ a ∈ S, w a := sum_nonneg hS
    cases t with
    | zero => simp
    | succ t =>
      rw [powersetCard_succ_insert hx, sum_union, sum_image, sum_insert hx]
      · have h1 : ∑ D ∈ S.powersetCard t, ∏ a ∈ insert x D, w a = w x * ∑ D ∈ S.powersetCard t, ∏ a ∈ D, w a := by
          rw [mul_sum]
          exact sum_congr rfl fun D hD => prod_insert fun h => hx ((mem_powersetCard.mp hD).1 h)
        rw [h1]
        have h2 := ih hS (t + 1)
        have h3 := mul_le_mul_of_nonneg_left (ih hS t) hx0
        have hf : (0 : ℝ) < t.factorial := by positivity
        have h4 : (∑ a ∈ S, w a) ^ (t + 1) / (t + 1).factorial + w x * ((∑ a ∈ S, w a) ^ t / t.factorial) =
            ((∑ a ∈ S, w a) ^ (t + 1) + (t + 1 : ℕ) * (∑ a ∈ S, w a) ^ t * w x) / (t + 1).factorial := by
          rw [Nat.factorial_succ]
          push_cast
          field_simp
        refine (add_le_add h2 h3).trans ?_
        rw [h4]
        gcongr
        rw [add_comm (w x)]
        have := pow_add_mul_le_add_pow hs0 (by positivity : 0 ≤ 2 * ∑ a ∈ S, w a + w x) (t + 1)
        simpa using this
      · intro D hD D' hD' he
        have h1 : x ∉ D := fun h => hx ((mem_powersetCard.mp hD).1 h)
        have h2 : x ∉ D' := fun h => hx ((mem_powersetCard.mp hD').1 h)
        rw [← erase_insert h1, ← erase_insert h2, he]
      · rw [disjoint_left]
        intro D hD hD'
        obtain ⟨D', _, rfl⟩ := mem_image.mp hD'
        exact hx ((mem_powersetCard.mp hD).1 (mem_insert_self x D'))

/-- `x^t / t! ≤ (e x / t)^t`. -/
lemma pow_div_factorial {x : ℝ} (hx : 0 ≤ x) {t : ℕ} (ht : 0 < t) :
    x ^ t / t.factorial ≤ (Real.exp 1 * x / t) ^ t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 : (t : ℝ) ^ t / t.factorial ≤ Real.exp t := Real.pow_div_factorial_le_exp _ ht'.le _
  have h2 : (Real.exp 1 * x / t) ^ t = x ^ t * Real.exp t / (t : ℝ) ^ t := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm (Real.exp _)]
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 (pow_nonneg hx t)]

end GrayFine.Cycles
