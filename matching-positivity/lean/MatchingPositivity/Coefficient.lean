module

public import Mathlib

/-! # The coefficient formula and Cauchy's estimate -/

@[expose] public section


open Finset PowerSeries

namespace MatchingPositivity

/-- `1 - α X` -/
noncomputable def lin (α : ℝ) : PowerSeries ℝ := 1 - C α * X

lemma lin_const (α : ℝ) : constantCoeff (lin α) = 1 := by simp [lin]

lemma lin_mul_inv (α : ℝ) : lin α * (lin α)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [lin_const]; exact one_ne_zero)

lemma lin_inv (α : ℝ) : (lin α)⁻¹ = PowerSeries.mk fun m => α ^ m := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [lin_const]; exact one_ne_zero)]
  ext m
  rw [lin, mul_sub, mul_one, map_sub, ← mul_assoc]
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_mul_X, coeff_mul_C]; simp [coeff_one, pow_succ]

/-- the generating function -/
noncomputable def genF (α β : ℝ) (p s : ℕ) : PowerSeries ℝ := (lin α)⁻¹ ^ p * (lin β)⁻¹ ^ s

/-- polynomials of low degree have no coefficient -/
lemma coeff_lin_pow {α : ℝ} {m j : ℕ} (h : m < j) : coeff j (lin α ^ m) = 0 := by
  induction m generalizing j with
  | zero => rw [pow_zero, coeff_one, if_neg (by omega)]
  | succ m ih =>
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ, lin, mul_sub, mul_one, map_sub, ← lin, ← mul_assoc, coeff_succ_mul_X,
      coeff_mul_C, ih (by omega), ih (by omega)]
    simp

lemma pow_mul_inv_pow (α : ℝ) {a b : ℕ} (h : b ≤ a) :
    lin α ^ a * (lin α)⁻¹ ^ b = lin α ^ (a - b) := by
  conv_lhs => rw [show a = (a - b) + b by omega, pow_add, mul_assoc, ← mul_pow, lin_mul_inv,
    one_pow, mul_one]

/-- with `β = 1 + α`, i.e. `1 - β X = (1 - α X) - X` -/
lemma coeff_basic (α : ℝ) {m p : ℕ} (hp : p ≤ m) :
    coeff p (lin (1 + α) ^ m * (lin α)⁻¹ ^ (m - p + 1)) = (-1) ^ p * m.choose p := by
  have h1 : lin (1 + α) = (-X) + lin α := by simp only [lin, map_add, map_one]; ring
  rw [h1, add_pow, sum_mul, map_sum, sum_eq_single p]
  · have : (-X : PowerSeries ℝ) ^ p * lin α ^ (m - p) * (m.choose p : PowerSeries ℝ) *
        (lin α)⁻¹ ^ (m - p + 1) = C ((-1) ^ p * (m.choose p : ℝ)) * ((lin α)⁻¹ * X ^ p) := by
      have e := pow_mul_inv_pow α (le_refl (m - p))
      rw [Nat.sub_self, pow_zero] at e
      rw [neg_pow]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      linear_combination ((-1) ^ p * X ^ p * (m.choose p : PowerSeries ℝ) * (lin α)⁻¹) * e
    rw [this, coeff_C_mul, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff,
      lin_inv]
    simp
  · intro s hs hsp
    have hs : s ≤ m := by have := mem_range.1 hs; omega
    rcases lt_or_gt_of_ne hsp with h | h
    · have : (-X : PowerSeries ℝ) ^ s * lin α ^ (m - s) * (m.choose s : PowerSeries ℝ) *
          (lin α)⁻¹ ^ (m - p + 1) =
            C ((-1) ^ s * (m.choose s : ℝ)) * (lin α ^ (p - s - 1) * X ^ s) := by
        have e := pow_mul_inv_pow α (show m - p + 1 ≤ m - s by omega)
        rw [show m - s - (m - p + 1) = p - s - 1 by omega] at e
        rw [neg_pow]
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        linear_combination ((-1) ^ s * X ^ s * (m.choose s : PowerSeries ℝ)) * e
      rw [this, coeff_C_mul, coeff_mul_X_pow', if_pos h.le, coeff_lin_pow (by omega), mul_zero]
    · have : (-X : PowerSeries ℝ) ^ s * lin α ^ (m - s) * (m.choose s : PowerSeries ℝ) *
          (lin α)⁻¹ ^ (m - p + 1) = ((-1) ^ s * lin α ^ (m - s) * (m.choose s : PowerSeries ℝ) *
          (lin α)⁻¹ ^ (m - p + 1)) * X ^ s := by rw [neg_pow]; ring
      rw [this, coeff_mul_X_pow', if_neg (by omega)]
  · intro h; exact absurd (mem_range.2 (by omega)) h

/-- the alternating sum is a coefficient of the generating function -/
theorem coeff_genF (β : ℝ) {n k M : ℕ} (hk : k ≤ n) (hM : n ≤ M) :
    coeff k (genF (β - 1) β (n - k + 1) (M - n)) =
      ∑ j ∈ range (k + 1), (-1) ^ (k - j) * (M.choose j : ℝ) * β ^ j * (n - j).choose (k - j) := by
  have hb := lin_mul_inv β
  have h1 : (lin β)⁻¹ = C β * X * (lin β)⁻¹ + 1 := by
    have : lin β = 1 - C β * X := rfl
    linear_combination hb - (lin β)⁻¹ * this
  have h2 : (lin β)⁻¹ ^ (M - n) = lin β ^ n * (lin β)⁻¹ ^ M := by
    conv_rhs => rw [show M = n + (M - n) by omega, pow_add, ← mul_assoc, ← mul_pow, hb, one_pow,
      one_mul]
  have h3 : genF (β - 1) β (n - k + 1) (M - n) = ∑ j ∈ range (M + 1),
      C ((M.choose j : ℝ) * β ^ j) *
        ((lin β ^ n * (lin β)⁻¹ ^ j * (lin (β - 1))⁻¹ ^ (n - k + 1)) * X ^ j) := by
    rw [genF, h2]
    conv_lhs => rw [h1, ← h1, show (lin β)⁻¹ ^ M = (C β * X * (lin β)⁻¹ + 1) ^ M by rw [← h1]]
    rw [add_pow, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, map_natCast, one_pow]; ring
  rw [h3, map_sum]
  have h4 : ∀ j ∈ range (M + 1), coeff k (C ((M.choose j : ℝ) * β ^ j) *
        ((lin β ^ n * (lin β)⁻¹ ^ j * (lin (β - 1))⁻¹ ^ (n - k + 1)) * X ^ j)) =
      if j ≤ k then (-1) ^ (k - j) * (M.choose j : ℝ) * β ^ j * (n - j).choose (k - j) else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_mul_X_pow']
    split_ifs with hj
    · rw [pow_mul_inv_pow β (hj.trans hk)]
      have := coeff_basic (β - 1) (m := n - j) (p := k - j) (by omega)
      rw [show (1 : ℝ) + (β - 1) = β by ring, show n - j - (k - j) = n - k by omega] at this
      rw [this]; ring
    · simp
  rw [sum_congr rfl h4, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j; simp only [mem_filter, mem_range]; omega

/-! ### Evaluation and Cauchy's estimate -/

/-- the series converges absolutely to the function on the disc of radius `ρ` -/
def Ev (F : PowerSeries ℝ) (f : ℂ → ℂ) (ρ : ℝ) : Prop :=
  ∀ w : ℂ, ‖w‖ < ρ → Summable (fun m => ‖((coeff m F : ℝ) : ℂ) * w ^ m‖) ∧
    ∑' m, ((coeff m F : ℝ) : ℂ) * w ^ m = f w

lemma Ev.mul {F G : PowerSeries ℝ} {f g : ℂ → ℂ} {ρ : ℝ} (hF : Ev F f ρ) (hG : Ev G g ρ) :
    Ev (F * G) (fun w => f w * g w) ρ := by
  intro w hw
  obtain ⟨h1, h2⟩ := hF w hw
  obtain ⟨h3, h4⟩ := hG w hw
  have e : ∀ m, ((coeff m (F * G) : ℝ) : ℂ) * w ^ m = ∑ x ∈ antidiagonal m,
      (((coeff x.1 F : ℝ) : ℂ) * w ^ x.1) * (((coeff x.2 G : ℝ) : ℂ) * w ^ x.2) := by
    intro m
    rw [coeff_mul]; push_cast
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← mem_antidiagonal.1 hx, pow_add]; ring
  have a1 := summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h3
  have a2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h3
  constructor
  · exact a1.congr fun m => by rw [e m]
  · rw [tsum_congr e, ← a2, h2, h4]

lemma Ev.pow {F : PowerSeries ℝ} {f : ℂ → ℂ} {ρ : ℝ} (hF : Ev F f ρ) (p : ℕ) :
    Ev (F ^ p) (fun w => f w ^ p) ρ := by
  induction p with
  | zero =>
    intro w _
    have : ∀ m, m ≠ 0 → ((coeff m ((F : PowerSeries ℝ) ^ 0) : ℝ) : ℂ) * w ^ m = 0 := by
      intro m hm; simp [coeff_one, hm]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm => ?_, ?_⟩
    · rw [this m (by simpa using hm), norm_zero]
    · rw [tsum_eq_single 0 this]; simp
  | succ p ih => simp only [pow_succ]; exact ih.mul hF

lemma Ev.lin_inv {α ρ : ℝ} (h : |α| * ρ ≤ 1) : Ev (lin α)⁻¹ (fun w => (1 - α * w)⁻¹) ρ := by
  intro w hw
  have h1 : ‖(α : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_lt_of_le (abs_nonneg α) with h0 | h0
    · rw [← h0]; simp
    · exact (mul_lt_mul_of_pos_left hw h0).trans_le h
  have e : ∀ m, ((coeff m (lin α)⁻¹ : ℝ) : ℂ) * w ^ m = ((α : ℂ) * w) ^ m := by
    intro m; rw [MatchingPositivity.lin_inv, coeff_mk]; push_cast; rw [mul_pow]
  simp only [e, norm_pow]
  exact ⟨summable_geometric_of_lt_one (norm_nonneg _) h1, tsum_geometric_of_norm_lt_one h1⟩

/-- Cauchy's estimate -/
lemma Ev.cauchy {F : PowerSeries ℝ} {f : ℂ → ℂ} {ρ r C : ℝ} (hF : Ev F f ρ) (hr : 0 < r)
    (hrρ : r < ρ) (hC : ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ C) (k : ℕ) : |coeff k F| ≤ C / r ^ k := by
  set p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun m => ((coeff m F : ℝ) : ℂ))
  have hρ : 0 < ρ := hr.trans hrρ
  have hps : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal ρ) := by
    refine ⟨?_, by simpa using hρ, ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
      refine p.le_radius_of_summable_norm ?_
      have hs' : (s : ℝ) < ρ := by
        have := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 hs; simpa using this
      have h1 := (hF (s : ℂ) (by simpa using hs')).1
      refine h1.congr fun m => ?_
      rw [FormalMultilinearSeries.ofScalars_norm]; simp
    · intro y hy
      have hy' : ‖y‖ < ρ := by
        simpa using hy
      obtain ⟨h1, h2⟩ := hF y hy'
      rw [zero_add, ← h2]
      have := h1.of_norm.hasSum
      refine this.congr_fun fun m => ?_
      simp [p, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm]
  have hd : DiffContOnCl ℂ f (Metric.ball 0 r) := by
    have h1 : DifferentiableOn ℂ f (Metric.eball (0 : ℂ) (ENNReal.ofReal ρ)) :=
      hps.differentiableOn
    refine (h1.mono ?_).diffContOnCl
    rw [closure_ball _ hr.ne', Metric.eball_ofReal]
    exact Metric.closedBall_subset_ball hrρ
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hd
    (C := C) fun z hz => hC z (by simpa using hz)
  have h3 := hps.factorial_smul (1 : ℂ) k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h3
  rw [← h3] at h2
  have h4 : (p k fun _ => (1 : ℂ)) = ((coeff k F : ℝ) : ℂ) := by
    simp [p, FormalMultilinearSeries.ofScalars_apply_eq]
  rw [h4, nsmul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
  have h5 : (0 : ℝ) < k.factorial := by positivity
  simp only [Complex.norm_natCast] at h2
  rw [mul_div_assoc] at h2
  exact le_of_mul_le_mul_left h2 h5

end MatchingPositivity
