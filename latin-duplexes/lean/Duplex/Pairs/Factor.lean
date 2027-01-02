module

public import Duplex.Pairs.Resummation
public import Duplex.Pairs.Powers
public import Duplex.Pairs.Linear

@[expose] public section

/-!
# The common factor: change of ring, size, and inverse
-/

namespace Duplex.Pairs
open Finset
open scoped BigOperators Classical

noncomputable section
variable {σ A A' : Type} [Fintype σ] [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A']

/-! ### Change of ring -/

lemma lap_map (φ : A →+* A') (B : Matrix σ σ A) (q : ℕ) (f : MvPolynomial σ A) :
    (lap (B.map φ) ^ q) (MvPolynomial.map φ f) = MvPolynomial.map φ ((lap B ^ q) f) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    simp only [lap_apply, laplace, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.pderiv_map, Matrix.map_apply]

lemma level_map (φ : A →+* A') (B : Matrix σ σ A) (q : ℕ) (f : MvPolynomial σ A) :
    level (B.map φ) q (MvPolynomial.map φ f) = φ (level B q f) := by
  have e (g : MvPolynomial σ A) : MvPolynomial.eval 0 (MvPolynomial.map φ g) = φ (MvPolynomial.eval 0 g) := by
    rw [MvPolynomial.map_eval]
    congr 2
    ext; simp
  simp only [level, LinearMap.coe_mk, AddHom.coe_mk, lap_map, e, map_mul, RingHom.map_rat_algebraMap]

lemma map_damp (φ : A →+* A') (N : ℕ) : MvPolynomial.map φ (damp N : MvPolynomial σ A) = damp N := by
  have c (k : ℕ) : φ (halves A k) = halves A' k := by rw [halves, halves, RingHom.map_rat_algebraMap]
  rw [damp_eq, damp_eq, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, MvPolynomial.map_C, c, map_pow, map_neg, squares, squares, map_sum]
  simp only [map_pow, MvPolynomial.map_X]

theorem factor_map (φ : A →+* A') (B : Matrix σ σ A) : factor (B.map φ) = PowerSeries.map φ (factor B) := by
  ext q
  rw [factor, coeff_value, PowerSeries.coeff_map, factor, coeff_value, ← level_map, mul_one, mul_one, map_damp]

/-! ### Size -/

/-- The coefficient series of the equation. -/
def drift (B : Matrix σ σ ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun q => if q = 0 then 0 else (-1) ^ (q - 1) * (B ^ (q + 1)).trace

lemma drift_eq (B : Matrix σ σ ℂ) : ∑ v, ∑ w, PowerSeries.C (B v w) * resolvent B w v = drift B := by
  ext q
  simp only [map_sum, PowerSeries.coeff_C_mul, resolvent, Matrix.of_apply, PowerSeries.coeff_mk, drift]
  split_ifs with h
  · simp
  · rw [pow_succ', Matrix.trace, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, mul_sum]
    exact sum_congr rfl fun w _ => by ring

lemma equation (B : Matrix σ σ ℂ) (hB : B.IsSymm) (tr : B.trace = 0) :
    2 * PowerSeries.derivative (factor B) = drift B * factor B := by
  rw [factor_equation B hB, tr, map_zero, sub_zero, drift_eq]

/-- The inverse solves the opposite equation. -/
lemma equation_inv (B : Matrix σ σ ℂ) (hB : B.IsSymm) (tr : B.trace = 0) :
    2 * PowerSeries.derivative (factor B)⁻¹ = -drift B * (factor B)⁻¹ := by
  have h : PowerSeries.constantCoeff (factor B) ≠ 0 := by rw [factor_zero]; exact one_ne_zero
  have e := equation B hB tr
  rw [PowerSeries.derivative_inv']
  have i := PowerSeries.mul_inv_cancel (factor B) h
  calc 2 * (-(factor B)⁻¹ ^ 2 * PowerSeries.derivative (factor B)) =
      -(factor B)⁻¹ ^ 2 * (2 * PowerSeries.derivative (factor B)) := by ring
    _ = -drift B * (factor B)⁻¹ * (factor B * (factor B)⁻¹) := by rw [e]; ring
    _ = _ := by rw [i, mul_one]

variable {B : Matrix σ σ ℂ} {θ r : ℝ}

lemma drift_bound (h : Small θ B) (hs : B.IsSymm) (ht : 0 ≤ θ) (hr : 0 ≤ r) (h1 : r * θ < 1) (n : ℕ) :
    ∑ q ∈ range n, ‖PowerSeries.coeff q (drift B)‖ * r ^ q ≤ energy B * r * (1 - r * θ)⁻¹ := by
  have e0 : 0 ≤ energy B := sum_nonneg fun _ _ => mass_nonneg _
  rcases n with _ | n
  · simpa using mul_nonneg (mul_nonneg e0 hr) (inv_nonneg.2 (by linarith))
  rw [sum_range_succ']
  simp only [drift, PowerSeries.coeff_mk, if_true, norm_zero, zero_mul, add_zero, Nat.succ_ne_zero, if_false,
    Nat.add_sub_cancel, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (h.trace hs ht q) (pow_nonneg hr _)).trans ?_
  calc ∑ q ∈ range n, energy B * θ ^ q * r ^ (q + 1) = energy B * r * ∑ q ∈ range n, (r * θ) ^ q := by
        rw [mul_sum]; exact sum_congr rfl fun q _ => by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geometric_le (mul_nonneg hr ht) h1 n) (mul_nonneg e0 hr)

/-- The bound for the factor and for its inverse. -/
def factorCost (E θ r : ℝ) : ℝ := Real.exp (E * r * (1 - r * θ)⁻¹ * r / 2)

theorem factor_bound (h : Small θ B) (hs : B.IsSymm) (tr : B.trace = 0) (ht : 0 ≤ θ) (hr : 0 ≤ r) (h1 : r * θ < 1) (n : ℕ) :
    ∑ q ∈ range n, ‖PowerSeries.coeff q (factor B)‖ * r ^ q ≤ factorCost (energy B) θ r :=
  growth_series _ _ (equation B hs tr) (factor_zero B) hr (drift_bound h hs ht hr h1) n

theorem factor_inv_bound (h : Small θ B) (hs : B.IsSymm) (tr : B.trace = 0) (ht : 0 ≤ θ) (hr : 0 ≤ r) (h1 : r * θ < 1)
    (n : ℕ) : ∑ q ∈ range n, ‖PowerSeries.coeff q (factor B)⁻¹‖ * r ^ q ≤ factorCost (energy B) θ r := by
  refine growth_series _ _ (equation_inv B hs tr) ?_ hr (fun n => ?_) n
  · rw [PowerSeries.constantCoeff_inv, factor_zero, inv_one]
  · simpa only [map_neg, norm_neg] using drift_bound h hs ht hr h1 n

/-- The factor at `τ = 1` is bounded below. -/
theorem factor_lower (h : Small θ B) (hs : B.IsSymm) (tr : B.trace = 0) (ht : 0 ≤ θ) (h1 : θ < 1) :
    Summable (fun q => ‖PowerSeries.coeff q (factor B)‖) ∧
      ‖∑' q, PowerSeries.coeff q (factor B)‖ ≤ factorCost (energy B) θ 1 ∧
      (factorCost (energy B) θ 1)⁻¹ ≤ ‖∑' q, PowerSeries.coeff q (factor B)‖ := by
  have b := factor_bound (r := 1) h hs tr ht zero_le_one (by simpa using h1)
  have b' := factor_inv_bound (r := 1) h hs tr ht zero_le_one (by simpa using h1)
  simp only [one_pow, mul_one] at b b'
  have s := summable_of_sum_range_le (fun _ => norm_nonneg _) b
  have s' := summable_of_sum_range_le (fun _ => norm_nonneg _) b'
  have u := Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) b
  have u' := Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) b'
  have e : (∑' q, PowerSeries.coeff q (factor B)) * ∑' q, PowerSeries.coeff q (factor B)⁻¹ = 1 := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s s', tsum_eq_single 0]
    · rw [← PowerSeries.coeff_mul, PowerSeries.mul_inv_cancel _ (by rw [factor_zero]; exact one_ne_zero)]; simp
    · intro q hq
      rw [← PowerSeries.coeff_mul, PowerSeries.mul_inv_cancel _ (by rw [factor_zero]; exact one_ne_zero),
        PowerSeries.coeff_one, if_neg hq]
  refine ⟨s, (norm_tsum_le_tsum_norm s).trans u, ?_⟩
  have c : 0 < factorCost (energy B) θ 1 := Real.exp_pos _
  rw [inv_le_iff_one_le_mul₀ c]
  calc (1 : ℝ) = ‖∑' q, PowerSeries.coeff q (factor B)‖ * ‖∑' q, PowerSeries.coeff q (factor B)⁻¹‖ := by
        rw [← norm_mul, e, norm_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm s').trans u') (norm_nonneg _)

end

end Duplex.Pairs
