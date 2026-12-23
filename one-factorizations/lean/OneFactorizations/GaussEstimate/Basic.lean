module

public import OneFactorizations.Steps

@[expose] public section

/-!
# The Gaussian integral representation of `Ik`: notation
-/

namespace OneFactorizations.GaussEstimate

open Finset Equiv MeasureTheory Real
open scoped Nat BigOperators

noncomputable section

/-- Real `k × k` matrices, as a plain product space (with its Lebesgue measure). -/
abbrev Mat (k : ℕ) := Fin k × Fin k → ℝ

variable {k N : ℕ}

/-- Squared Frobenius norm. -/
def sq (x : Mat k) : ℝ := ∑ p, x p ^ 2

/-- The permutation product. -/
def tp (x : Mat k) (σ : Perm (Fin k)) : ℝ := ∏ i, x (i, σ i)

/-- The permanent. -/
def per (x : Mat k) : ℝ := ∑ σ, tp x σ

/-- The Gaussian weight. -/
def gw (x : Mat k) : ℝ := Real.exp (-(1 / 2) * sq x)

lemma sq_nonneg' (x : Mat k) : 0 ≤ sq x := sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_sq : Continuous (sq (k := k)) :=
  continuous_finsetSum _ fun p _ => (continuous_apply p).pow 2

lemma continuous_tp (σ : Perm (Fin k)) : Continuous fun x : Mat k => tp x σ :=
  continuous_finsetProd _ fun _ _ => continuous_apply _

lemma continuous_per : Continuous (per (k := k)) :=
  continuous_finsetSum _ fun σ _ => continuous_tp σ

/-! ## Gaussian integrals -/

lemma integrable_exp_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Mat k => Real.exp (-b * sq x)) := by
  have h := Integrable.fintype_prod (ι := Fin k × Fin k) (f := fun _ x => Real.exp (-b * x ^ 2))
    (μ := fun _ => (volume : Measure ℝ)) (fun _ => integrable_exp_neg_mul_sq hb)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [sq, mul_sum, Real.exp_sum]

lemma integral_exp_sq {b : ℝ} :
    ∫ x : Mat k, Real.exp (-b * sq x) = Real.sqrt (π / b) ^ (k * k) := by
  have h := integral_fintype_prod_volume_eq_pow (ι := Fin k × Fin k)
    (fun x : ℝ => Real.exp (-b * x ^ 2))
  rw [integral_gaussian, Fintype.card_prod, Fintype.card_fin] at h
  rw [← h]
  congr 1
  funext x
  simp only [sq, mul_sum, Real.exp_sum]

/-- The one dimensional Gaussian moments. -/
def mom (m : ℕ) : ℝ := if Even m then ((m - 1)‼ : ℝ) else 0

lemma integral_moment (m : ℕ) :
    ∫ x : ℝ, x ^ m * Real.exp (-(1 / 2) * x ^ 2) = Real.sqrt (2 * π) * mom m := by
  unfold mom
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have hr' : m = 2 * r := by omega
    subst hr'
    have e : (fun x : ℝ => x ^ (2 * r) * Real.exp (-(1 / 2) * x ^ 2)) =
        fun x => (fun y : ℝ => y ^ ((2 * r : ℕ) : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ))) |x| := by
      funext x
      simp only [Real.rpow_natCast, Real.rpow_two, sq_abs, pow_mul]
    rw [e, integral_comp_abs (f := fun y : ℝ =>
      y ^ ((2 * r : ℕ) : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ))),
      integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by
        have : (0 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith) (by norm_num)]
    have e1 : (((2 * r : ℕ) : ℝ) + 1) / 2 = (r : ℝ) + 1 / 2 := by push_cast; ring
    have e2 : (-(((2 * r : ℕ) : ℝ) + 1) / 2) = -((r : ℝ) + 1 / 2) := by push_cast; ring
    rw [e1, e2, Real.Gamma_nat_add_half]
    have e3 : (1 / 2 : ℝ) ^ (-((r : ℝ) + 1 / 2)) = 2 ^ r * Real.sqrt 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
        Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]
      norm_num
    rw [e3, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  · have ho : Odd m := Nat.not_even_iff_odd.1 h
    have := integral_neg_eq_self (fun x : ℝ => x ^ m * Real.exp (-(1 / 2) * x ^ 2)) volume
    simp only [ho.neg_pow, neg_sq, neg_mul] at this
    rw [integral_neg] at this
    simp only [mul_zero, neg_mul]
    linarith

lemma integrable_moment (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m * Real.exp (-(1 / 2) * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (m : ℝ))
    (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith)
  simpa only [Real.rpow_natCast] using h

/-! ## Expansion of `per ^ N` -/

lemma prod_tp (x : Mat k) (P : Fin N → Perm (Fin k)) :
    ∏ v, tp x (P v) = ∏ p : Fin k × Fin k, x p ^ (cell P p.1 p.2).card := by
  unfold tp
  rw [prod_comm, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_fiberwise' univ (fun v => P v i) (fun j => x (i, j))]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_const]
  rfl

lemma per_pow (x : Mat k) (N : ℕ) :
    per x ^ N = ∑ P : Fin N → Perm (Fin k), ∏ v, tp x (P v) := by
  unfold per
  rw [← Fin.prod_const, Fintype.prod_sum]

lemma gaussW_eq_prod (P : Fin N → Perm (Fin k)) :
    gaussW P = ∏ p : Fin k × Fin k, mom (cell P p.1 p.2).card := by
  unfold gaussW mom
  rw [Fintype.prod_prod_type]

lemma integral_prod_tp (P : Fin N → Perm (Fin k)) :
    ∫ x : Mat k, (∏ v, tp x (P v)) * gw x = Real.sqrt (2 * Real.pi) ^ (k * k) * gaussW P := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin k × Fin k)
    (fun p y => y ^ (cell P p.1 p.2).card * Real.exp (-(1 / 2) * y ^ 2))
  simp only [integral_moment] at h
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    ← gaussW_eq_prod] at h
  rw [← h]
  congr 1
  funext x
  rw [prod_tp, gw, sq, mul_sum, Real.exp_sum, prod_mul_distrib]

lemma integrable_prod_tp (P : Fin N → Perm (Fin k)) :
    Integrable (fun x : Mat k => (∏ v, tp x (P v)) * gw x) := by
  have h := Integrable.fintype_prod (ι := Fin k × Fin k)
    (f := fun p y => y ^ (cell P p.1 p.2).card * Real.exp (-(1 / 2) * y ^ 2))
    (μ := fun _ => (volume : Measure ℝ)) (fun _ => integrable_moment _)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [prod_tp, gw, sq, mul_sum, Real.exp_sum, prod_mul_distrib]

lemma integrable_per_pow (N : ℕ) : Integrable (fun x : Mat k => per x ^ N * gw x) := by
  simp only [per_pow, sum_mul]
  exact integrable_finsetSum _ fun P _ => integrable_prod_tp P

/-- `I_k = E (per X)^N`. -/
theorem integral_per_pow (N : ℕ) :
    ∫ x : Mat k, per x ^ N * gw x = Real.sqrt (2 * Real.pi) ^ (k * k) * Ik N k := by
  simp only [per_pow, sum_mul]
  rw [integral_finsetSum _ fun P _ => integrable_prod_tp P, Ik, mul_sum]
  exact sum_congr rfl fun P _ => integral_prod_tp P

end

end OneFactorizations.GaussEstimate
