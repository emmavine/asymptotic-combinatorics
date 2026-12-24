module

public import TwoFactorizations.GaussType

/-!
# The Gaussian integral of the Hessian form of `log Φ₂`

The form is `Q2 U = Qf (U ⊗ J₂)`, with the eigenvalue `4/k` on the matrices `u_i + v_j` and `4 hh (2k)` on the
orthogonal complement.
-/

@[expose] public section

namespace TwoFactorizations.Gauss

open Finset MeasureTheory LinearMap
open OneFactorizations.GaussEstimate
open scoped Real

noncomputable section

export OneFactorizations.GaussEstimate (proj)

variable {k : ℕ}

/-- The Hessian form at the all-ones matrix. -/
def Q2 (U : Mat k) : ℝ := Qf (dbl U)

lemma cast2 (k : ℕ) : ((k * 2 : ℕ) : ℝ) = k * 2 := by push_cast; ring

lemma rsum_dbl (U : Mat k) (r : Fin (k * 2)) : rsum (dbl U) r = 2 * rsum U (hb r) :=
  sum_hb fun j => U (hb r, j)

lemma csum_dbl (U : Mat k) (r : Fin (k * 2)) : csum (dbl U) r = 2 * csum U (hb r) :=
  sum_hb fun i => U (i, hb r)

lemma tot_dbl (U : Mat k) : tot (dbl U) = 4 * tot U := sum_dbl (fun a => a) U

lemma R2_dbl (U : Mat k) : R2 (dbl U) = 8 * R2 U := by
  unfold R2
  simp only [rsum_dbl]
  rw [sum_hb fun i => (2 * rsum U i) ^ 2, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma C2_dbl (U : Mat k) : C2 (dbl U) = 8 * C2 U := by
  unfold C2
  simp only [csum_dbl]
  rw [sum_hb fun i => (2 * csum U i) ^ 2, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma Q2_eq (hk : 3 ≤ k) (U : Mat k) :
    Q2 U = 4 * hh (k * 2) * sq U + (4 / k - 4 * hh (k * 2)) * sq (proj k U) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (k : ℝ) * 2 - 1 ≠ 0 := by linarith
  have kne : (k : ℝ) ≠ 0 := by linarith
  unfold Q2
  rw [sq_proj (by omega)]
  unfold Qf hh
  rw [R2_dbl, C2_dbl, tot_dbl, sq_dbl, cast2]
  field_simp
  ring

/-- `hh (2k)` against `1/k`. -/
lemma h2_ge (hk : 3 ≤ k) : 1 / (4 * (k : ℝ)) ≤ hh (k * 2) := by
  have h := hh_ge (k := k * 2) (by omega)
  rw [cast2] at h
  refine le_trans (le_of_eq ?_) h
  ring

lemma h2_pos (hk : 3 ≤ k) : 0 < hh (k * 2) := hh_pos (by omega)

lemma Q2_ge (hk : 3 ≤ k) (U : Mat k) : 4 * hh (k * 2) * sq U ≤ Q2 U := by
  have h := Qf_ge (k := k * 2) (by omega) (dbl U)
  rw [sq_dbl] at h
  unfold Q2
  linarith

lemma continuous_Q2 : Continuous (Q2 (k := k)) := continuous_Qf.comp continuous_dbl

/-! ## A linear square root -/

/-- `α` on the complement, `γ` on the matrices `u_i + v_j`. -/
def Lm (k : ℕ) (α γ : ℝ) : Mat k →ₗ[ℝ] Mat k := α • LinearMap.id + (γ - α) • proj k

lemma sq_Lm (hk : 0 < k) (α γ : ℝ) (U : Mat k) :
    sq (Lm k α γ U) = α ^ 2 * sq U + (γ ^ 2 - α ^ 2) * sq (proj k U) := by
  have e : sq (Lm k α γ U) = α ^ 2 * sq U + 2 * α * (γ - α) * ∑ p, U p * proj k U p +
      (γ - α) ^ 2 * sq (proj k U) := by
    unfold sq
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have : Lm k α γ U p = α * U p + (γ - α) * proj k U p := rfl
    rw [this]; ring
  rw [e, inner_proj_self hk]
  ring

lemma det_Lm (hk : 0 < k) (α γ : ℝ) :
    LinearMap.det (Lm k α γ) = γ ^ (2 * k - 1) * α ^ ((k - 1) * (k - 1)) := by
  have hp : LinearMap.IsProj (LinearMap.range (proj k)) (proj k) :=
    ⟨fun x => LinearMap.mem_range_self _ x, fun x ⟨y, hy⟩ => by rw [← hy, proj_idem hk]⟩
  have r : Module.finrank ℝ (LinearMap.range (proj k)) = 2 * k - 1 := by
    have h := hp.trace
    rw [trace_proj hk] at h
    have h' : (Module.finrank ℝ (LinearMap.range (proj k)) : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by
      rw [← h, Nat.cast_sub (by omega)]
      simp
    exact_mod_cast h'
  have z : Module.finrank ℝ (LinearMap.ker (proj k)) = (k - 1) * (k - 1) := by
    have h := LinearMap.finrank_range_add_finrank_ker (proj k)
    rw [r, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at h
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    simp only [Nat.add_sub_cancel]
    omega
  set e := (LinearMap.range (proj k)).prodEquivOfIsCompl (LinearMap.ker (proj k)) hp.isCompl with he
  obtain ⟨β, hβ⟩ : ∃ β, β = γ - α := ⟨_, rfl⟩
  have hγ : γ = α + β := by rw [hβ]; ring
  have T : Lm k α γ = e.conj (LinearMap.prodMap ((α + β) • LinearMap.id) (α • LinearMap.id)) := by
    have P := hp.eq_conj_prodMap
    rw [← he] at P
    have : LinearMap.prodMap ((α + β) • (LinearMap.id : LinearMap.range (proj k) →ₗ[ℝ] _))
          (α • (LinearMap.id : LinearMap.ker (proj k) →ₗ[ℝ] _)) =
        α • LinearMap.id + β • LinearMap.prodMap LinearMap.id 0 := by
      refine LinearMap.ext fun x => Prod.ext ?_ ?_
      · simp [add_smul]
      · simp
    rw [this, map_add, map_smul, map_smul, ← P, LinearEquiv.conj_id, hβ]
    rfl
  rw [T, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, r, z, mul_one,
    mul_one, hγ]

/-- A linear square root of `Q2`. -/
def Tm2 (k : ℕ) : Mat k →ₗ[ℝ] Mat k := Lm k (Real.sqrt (4 * hh (k * 2))) (Real.sqrt (4 / k))

lemma sq_Tm2 (hk : 3 ≤ k) (U : Mat k) : sq (Tm2 k U) = Q2 U := by
  have := h2_pos hk
  unfold Tm2
  rw [sq_Lm (by omega), Q2_eq hk, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

lemma det_Tm2 (hk : 3 ≤ k) : LinearMap.det (Tm2 k) =
    Real.sqrt (4 / k) ^ (2 * k - 1) * Real.sqrt (4 * hh (k * 2)) ^ ((k - 1) * (k - 1)) :=
  det_Lm (by omega) _ _

lemma det_Tm2_pos (hk : 3 ≤ k) : 0 < LinearMap.det (Tm2 k) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have := h2_pos hk
  rw [det_Tm2 hk]
  have h1 : 0 < Real.sqrt (4 / k) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < Real.sqrt (4 * hh (k * 2)) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma det_Tm2_le (hk : 3 ≤ k) : LinearMap.det (Tm2 k) ≤ 2 ^ (k * k) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 := h2_pos hk
  have h1 := hh_le_one (k := k * 2) (by omega)
  rw [det_Tm2 hk]
  have a : Real.sqrt (4 / k) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]; linarith
  have b : Real.sqrt (4 * hh (k * 2)) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) a _) (pow_le_pow_left₀ (Real.sqrt_nonneg _) b _)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [this, Nat.add_sub_cancel]
  ring

/-! ## The integral -/

/-- The value of `∫ exp (-c Q2)`. -/
def G2 (k : ℕ) (c : ℝ) : ℝ := (LinearMap.det (Tm2 k))⁻¹ * Real.sqrt (π / c) ^ (k * k)

lemma integrable_Q2 (hk : 3 ≤ k) {c : ℝ} (hc : 0 < c) :
    Integrable (fun U : Mat k => Real.exp (-c * Q2 U)) := by
  have h0 := h2_pos hk
  refine (integrable_exp_sq (k := k) (b := c * (4 * hh (k * 2))) (by positivity)).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_Q2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (Q2_ge hk U) hc.le
  linarith

lemma integral_Q2 (hk : 3 ≤ k) {c : ℝ} : ∫ U : Mat k, Real.exp (-c * Q2 U) = G2 k c := by
  have d0 := det_Tm2_pos hk
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi d0.ne'
  have m : Measurable (Tm2 k) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have c2 : Continuous fun x : Mat k => Real.exp (-c * sq x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_sq)
  have e := integral_map (μ := volume) m.aemeasurable
    (f := fun x : Mat k => Real.exp (-c * sq x)) c2.aestronglyMeasurable
  rw [h, integral_smul_measure, integral_exp_sq,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 d0), smul_eq_mul] at e
  unfold G2
  rw [e]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    change _ = Real.exp (-c * sq (Tm2 k U))
    rw [sq_Tm2 hk])

lemma G2_half (c : ℝ) (hc : 0 < c) : G2 k (c / 2) = Real.sqrt 2 ^ (k * k) * G2 k c := by
  unfold G2
  have : π / (c / 2) = 2 * (π / c) := by field_simp
  rw [this, Real.sqrt_mul (by norm_num), mul_pow]
  ring

lemma G2_ge (hk : 3 ≤ k) (c : ℝ) : Real.sqrt (π / c) ^ (k * k) ≤ 2 ^ (k * k) * G2 k c := by
  have d0 := det_Tm2_pos hk
  unfold G2
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (by positivity) ?_
  rw [← div_eq_mul_inv, one_le_div d0]
  exact det_Tm2_le hk

/-- Gaussian tail. -/
lemma tail_Q2 (hk : 3 ≤ k) {c ρ : ℝ} (hc : 0 < c) :
    ∫ U in {U : Mat k | ρ ^ 2 ≤ sq U}, Real.exp (-c * Q2 U) ≤
      Real.exp (-(c / 2 * hh (k * 2) * (2 * ρ) ^ 2)) * Real.sqrt 2 ^ (k * k) * G2 k c := by
  have hc2 : 0 < c / 2 := by linarith
  have h0 := h2_pos hk
  have ms : MeasurableSet {U : Mat k | ρ ^ 2 ≤ sq U} :=
    (isClosed_le continuous_const continuous_sq).measurableSet
  rw [mul_assoc, ← G2_half c hc, ← integral_Q2 hk, ← integral_const_mul]
  refine le_trans (setIntegral_mono_on (integrable_Q2 hk hc).integrableOn
    ((integrable_Q2 hk hc2).const_mul _).integrableOn ms fun U hU => ?_)
    (setIntegral_le_integral ((integrable_Q2 hk hc2).const_mul _)
      (Filter.Eventually.of_forall fun U => by positivity))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : 4 * hh (k * 2) * ρ ^ 2 ≤ Q2 U :=
    (mul_le_mul_of_nonneg_left hU (by positivity)).trans (Q2_ge hk U)
  have := mul_le_mul_of_nonneg_left h1 hc2.le
  linarith

end

end TwoFactorizations.Gauss
