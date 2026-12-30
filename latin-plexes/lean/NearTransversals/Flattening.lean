module

public import NearTransversals.AppliedContour
public import NearTransversals.LocalizationBound

@[expose] public section

/-!
# Flattenings of marked arrays

Taking the modulus of the marker produces a new polystochastic array
which dominates each complex coefficient after scaling by √n.
-/

namespace NearTransversals

open Finset Prox Contour

noncomputable section

variable {n : ℕ} {w : Array3 n}

def rotateArray (w : Array3 n) : Array3 n := fun i j k => w k i j

theorem Polystochastic.rotate (h : Polystochastic w) : Polystochastic (rotateArray w) where
  nonneg i j k := h.nonneg _ _ _
  symbol i j := h.row _ _
  column i k := h.symbol _ _
  row j k := h.column _ _

def tilted (w : Array3 n) (t : ℝ) : Array3 n :=
  fun i j k => (w i j k + t / n) / (1+t)

theorem tilted_line (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (v : Fin n → ℝ)
    (hv : ∑ i, v i = 1) : ∑ i, (v i + t / n) / (1+t) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← sum_div, sum_add_distrib, hv, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hn', div_self (by positivity)]

theorem Polystochastic.tilt (h : Polystochastic w) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    Polystochastic (tilted w t) where
  nonneg i j k := div_nonneg (add_nonneg (h.nonneg i j k) (by positivity)) (by positivity)
  symbol i j := tilted_line hn ht _ (h.symbol i j)
  column i k := tilted_line hn ht _ (h.column i k)
  row j k := tilted_line hn ht _ (h.row j k)

def coeff (w : Array3 n) (ζ : ℂ) : Prox.Tensor (Fin n) :=
  fun i j k => ((w i j k : ℂ) + ζ / n) / (1 + (‖ζ‖:ℂ)) / (Real.sqrt n : ℂ)

theorem coeff_norm (h : Polystochastic w) (ζ : ℂ) (i j k : Fin n) :
    ‖coeff w ζ i j k‖ ≤ tilted w ‖ζ‖ i j k / Real.sqrt n := by
  have hz : ‖1+(‖ζ‖:ℂ)‖ = 1+‖ζ‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have he := norm_add_le (w i j k : ℂ) (ζ / n)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg i j k),
    norm_div, Complex.norm_natCast] at he
  rw [coeff, norm_div, norm_div, hz, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), tilted]
  gcongr

theorem prob_cauchy {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (v : ι → ℝ) :
    (∑ i, p i * v i)^2 ≤ ∑ i, p i * v i^2 := by
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i => p i * v i) (f := p) (g := fun i => p i * v i^2)
    (fun i _ => hp i) (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => by exact le_of_eq (by ring))
  rwa [hs, one_mul] at hh

theorem coeff_line (h : Polystochastic w) (hn : 0 < n) (ζ : ℂ)
    (x : Fin n → ℂ) (j k : Fin n) :
    ‖∑ i, coeff w ζ i j k * x i‖^2 ≤
      (∑ i, tilted w ‖ζ‖ i j k * ‖x i‖^2) / n := by
  have ht := h.tilt hn (norm_nonneg ζ)
  have he : ‖∑ i, coeff w ζ i j k * x i‖ ≤ (∑ i, tilted w ‖ζ‖ i j k * ‖x i‖) /
      Real.sqrt n := by
    rw [sum_div]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (coeff_norm h ζ i j k) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  exact div_le_div_of_nonneg_right (prob_cauchy _ (fun i => ht.nonneg i j k) (ht.row j k)
    (fun i => ‖x i‖)) (by positivity)

theorem Polystochastic.flatten (h : Polystochastic w) (hn : 0 < n) (ζ : ℂ)
    (x : Fin n → ℂ) :
    ∑ j, ∑ k, ‖∑ i, coeff w ζ i j k * x i‖^2 ≤ ∑ i, ‖x i‖^2 := by
  have ht := h.tilt hn (norm_nonneg ζ)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => coeff_line h hn ζ x j k) ?_
  have hu (j : Fin n) :
      ∑ k, (∑ i, tilted w ‖ζ‖ i j k * ‖x i‖^2) / n = (∑ i, ‖x i‖^2) / n := by
    rw [← sum_div, sum_comm]
    simp only [← sum_mul, ht.symbol, one_mul]
  simp only [hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn',
    le_refl]

end

end NearTransversals
