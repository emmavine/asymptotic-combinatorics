module

public import OneFactorizations.GaussEstimate.Local

@[expose] public section

/-!
# The Gaussian integral of the Hessian form
-/

namespace OneFactorizations.GaussEstimate

open Finset MeasureTheory LinearMap
open scoped Real

noncomputable section

variable {k : ℕ}

/-- Orthogonal projection onto the matrices `u_i + v_j`. -/
def proj (k : ℕ) : Mat k →ₗ[ℝ] Mat k where
  toFun U p := rsum U p.1 / k + csum U p.2 / k - tot U / k ^ 2
  map_add' U V := by
    funext p
    simp only [rsum, csum, tot, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' c U := by
    funext p
    simp only [rsum, csum, tot, Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
    ring

lemma proj_apply (U : Mat k) (i j : Fin k) :
    proj k U (i, j) = rsum U i / k + csum U j / k - tot U / k ^ 2 := rfl

lemma tot_eq_csum (U : Mat k) : tot U = ∑ j, csum U j := Fintype.sum_prod_type_right _

lemma rsum_proj (hk : 0 < k) (U : Mat k) (i : Fin k) : rsum (proj k U) i = rsum U i := by
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have : rsum (proj k U) i = ∑ j, (rsum U i / k + csum U j / k - tot U / k ^ 2) := rfl
  rw [this, sum_sub_distrib, sum_add_distrib, sum_const, sum_const, ← sum_div,
    ← tot_eq_csum, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

lemma csum_proj (hk : 0 < k) (U : Mat k) (j : Fin k) : csum (proj k U) j = csum U j := by
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have : csum (proj k U) j = ∑ i, (rsum U i / k + csum U j / k - tot U / k ^ 2) := rfl
  rw [this, sum_sub_distrib, sum_add_distrib, sum_const, sum_const, ← sum_div,
    ← tot_eq_rsum, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

lemma tot_proj (hk : 0 < k) (U : Mat k) : tot (proj k U) = tot U := by
  rw [tot_eq_rsum, tot_eq_rsum U]
  exact sum_congr rfl fun i _ => rsum_proj hk U i

lemma proj_idem (hk : 0 < k) (U : Mat k) : proj k (proj k U) = proj k U := by
  funext ⟨i, j⟩
  rw [proj_apply, proj_apply, rsum_proj hk, csum_proj hk, tot_proj hk]

lemma inner_proj (hk : 0 < k) (U V : Mat k) :
    ∑ p, V p * proj k U p =
      ∑ i, rsum V i * rsum U i / k + ∑ j, csum V j * csum U j / k - tot V * tot U / k ^ 2 := by
  have e : ∀ i j : Fin k, V (i, j) * proj k U (i, j) =
      V (i, j) * (rsum U i / k) + V (i, j) * (csum U j / k) - V (i, j) * (tot U / k ^ 2) := by
    intro i j; rw [proj_apply]; ring
  rw [Fintype.sum_prod_type]
  simp only [e, sum_sub_distrib, sum_add_distrib]
  congr 1
  · congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul, mul_div_assoc]
      rfl
    · rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, mul_div_assoc]
      rfl
  · simp only [← sum_mul]
    rw [mul_div_assoc, tot_eq_rsum V]
    rfl

lemma sq_proj (hk : 0 < k) (U : Mat k) :
    sq (proj k U) = R2 U / k + C2 U / k - tot U ^ 2 / k ^ 2 := by
  have h := inner_proj hk U (proj k U)
  have e : sq (proj k U) = ∑ p, proj k U p * proj k U p := sum_congr rfl fun p _ => pow_two _
  rw [e, h, tot_proj hk, R2, C2, sum_div, sum_div]
  simp only [rsum_proj hk, csum_proj hk, ← pow_two]

lemma inner_proj_self (hk : 0 < k) (U : Mat k) : ∑ p, U p * proj k U p = sq (proj k U) := by
  rw [inner_proj hk, sq_proj hk, R2, C2, sum_div, sum_div]
  simp only [← pow_two]

/-- The Hessian eigenvalue on the orthogonal complement. -/
def hh (k : ℕ) : ℝ := ((k : ℝ) - 2) / (k * (k - 1))

lemma hh_pos (hk : 3 ≤ k) : 0 < hh k := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

lemma hh_ge (hk : 3 ≤ k) : 1 / (2 * (k : ℝ)) ≤ hh k := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold hh
  rw [div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
  nlinarith

lemma hh_le_one (hk : 3 ≤ k) : hh k ≤ 1 := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold hh
  rw [div_le_one (mul_pos (by linarith) (by linarith))]
  nlinarith

/-- A linear square root of `Qf`. -/
def Tm (k : ℕ) : Mat k →ₗ[ℝ] Mat k :=
  Real.sqrt (hh k) • LinearMap.id + (Real.sqrt (2 / k) - Real.sqrt (hh k)) • proj k

lemma sq_Tm (hk : 3 ≤ k) (U : Mat k) : sq (Tm k U) = Qf U := by
  have k0 : 0 < k := by omega
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set α := Real.sqrt (hh k) with hα
  set β := Real.sqrt (2 / k) - Real.sqrt (hh k) with hβ
  have e : sq (Tm k U) = α ^ 2 * sq U + 2 * α * β * ∑ p, U p * proj k U p +
      β ^ 2 * sq (proj k U) := by
    unfold sq
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have : Tm k U p = α * U p + β * proj k U p := rfl
    rw [this]; ring
  have a2 : α ^ 2 = hh k := Real.sq_sqrt (hh_pos hk).le
  have ab : (α + β) ^ 2 = 2 / k := by
    rw [hβ, hα, add_sub_cancel, Real.sq_sqrt (by positivity)]
  have : 2 * α * β + β ^ 2 = 2 / k - hh k := by
    rw [← ab, ← a2]; ring
  rw [e, inner_proj_self k0, a2,
    show hh k * sq U + 2 * α * β * sq (proj k U) + β ^ 2 * sq (proj k U) =
      hh k * sq U + (2 * α * β + β ^ 2) * sq (proj k U) by ring, this, sq_proj k0]
  have k1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have kne : (k : ℝ) ≠ 0 := by linarith
  unfold Qf hh
  field_simp
  ring

lemma Qf_ge (hk : 3 ≤ k) (U : Mat k) : hh k * sq U ≤ Qf U := by
  have k0 : 0 < k := by omega
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have kne : (k : ℝ) ≠ 0 := by linarith
  have e : Qf U = hh k * sq U + sq (proj k U) / (k - 1) := by
    rw [sq_proj k0]
    unfold Qf hh
    field_simp
    ring
  rw [e]
  have : 0 ≤ sq (proj k U) / (k - 1) := div_nonneg (sq_nonneg' _) (by linarith)
  linarith

/-! ## Determinant -/

lemma trace_proj (hk : 0 < k) : LinearMap.trace ℝ (Mat k) (proj k) = 2 * (k : ℝ) - 1 := by
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin k × Fin k))]
  have diag : ∀ p : Fin k × Fin k,
      (LinearMap.toMatrix (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (proj k)) p p =
        1 / k + 1 / k - 1 / k ^ 2 := by
    rintro ⟨i, j⟩
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, proj_apply]
    have r : rsum (Pi.single (i, j) (1 : ℝ) : Mat k) i = 1 := by
      unfold rsum
      rw [sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have c : csum (Pi.single (i, j) (1 : ℝ) : Mat k) j = 1 := by
      unfold csum
      rw [sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have t : tot (Pi.single (i, j) (1 : ℝ) : Mat k) = 1 := by
      unfold tot
      rw [sum_pi_single']
      simp
    rw [r, c, t]
  unfold Matrix.trace Matrix.diag
  rw [sum_congr rfl fun p _ => diag p, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma det_Tm (hk : 3 ≤ k) : LinearMap.det (Tm k) =
    Real.sqrt (2 / k) ^ (2 * k - 1) * Real.sqrt (hh k) ^ ((k - 1) * (k - 1)) := by
  have k0 : 0 < k := by omega
  have hp : LinearMap.IsProj (LinearMap.range (proj k)) (proj k) :=
    ⟨fun x => LinearMap.mem_range_self _ x, fun x ⟨y, hy⟩ => by rw [← hy, proj_idem k0]⟩
  have r : Module.finrank ℝ (LinearMap.range (proj k)) = 2 * k - 1 := by
    have h := hp.trace
    rw [trace_proj k0] at h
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
  set e := (LinearMap.range (proj k)).prodEquivOfIsCompl (LinearMap.ker (proj k)) hp.isCompl
    with he
  set α := Real.sqrt (hh k) with hα
  set β := Real.sqrt (2 / k) - Real.sqrt (hh k) with hβ
  have T : Tm k = e.conj (LinearMap.prodMap ((α + β) • LinearMap.id) (α • LinearMap.id)) := by
    have P := hp.eq_conj_prodMap
    rw [← he] at P
    have : LinearMap.prodMap ((α + β) • (LinearMap.id : LinearMap.range (proj k) →ₗ[ℝ] _))
          (α • (LinearMap.id : LinearMap.ker (proj k) →ₗ[ℝ] _)) =
        α • LinearMap.id + β • LinearMap.prodMap LinearMap.id 0 := by
      refine LinearMap.ext fun x => Prod.ext ?_ ?_
      · simp [add_smul]
      · simp
    rw [this, map_add, map_smul, map_smul, ← P, LinearEquiv.conj_id]
    rfl
  rw [T, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, r, z, mul_one,
    mul_one, hβ, hα, add_sub_cancel]

/-! ## The integral -/

/-- The value of `∫ exp (-c Qf)`. -/
def Gc (k : ℕ) (c : ℝ) : ℝ := (LinearMap.det (Tm k))⁻¹ * Real.sqrt (π / c) ^ (k * k)

lemma det_Tm_pos (hk : 3 ≤ k) : 0 < LinearMap.det (Tm k) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [det_Tm hk]
  have h1 : 0 < Real.sqrt (2 / k) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < Real.sqrt (hh k) := Real.sqrt_pos.2 (hh_pos hk)
  positivity

lemma det_Tm_le_one (hk : 3 ≤ k) : LinearMap.det (Tm k) ≤ 1 := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [det_Tm hk]
  refine mul_le_one₀ (pow_le_one₀ (Real.sqrt_nonneg _) ?_) (by positivity)
    (pow_le_one₀ (Real.sqrt_nonneg _) ?_)
  · rw [Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  · rw [Real.sqrt_le_one]
    exact hh_le_one hk

lemma continuous_Qf : Continuous (Qf (k := k)) := by
  unfold Qf tot R2 C2 rsum csum sq
  fun_prop

lemma integrable_Qf (hk : 3 ≤ k) {c : ℝ} (hc : 0 < c) :
    Integrable (fun U : Mat k => Real.exp (-c * Qf U)) := by
  refine (integrable_exp_sq (k := k) (mul_pos hc (hh_pos hk))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_Qf)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (Qf_ge hk U) hc.le
  nlinarith

lemma integral_Qf (hk : 3 ≤ k) {c : ℝ} :
    ∫ U : Mat k, Real.exp (-c * Qf U) = Gc k c := by
  have d0 := det_Tm_pos hk
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi d0.ne'
  have m : Measurable (Tm k) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have c2 : Continuous fun x : Mat k => Real.exp (-c * sq x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_sq)
  have e := integral_map (μ := volume) m.aemeasurable
    (f := fun x : Mat k => Real.exp (-c * sq x)) c2.aestronglyMeasurable
  rw [h, integral_smul_measure, integral_exp_sq,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 d0), smul_eq_mul] at e
  unfold Gc
  rw [e]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    change _ = Real.exp (-c * sq (Tm k U))
    rw [sq_Tm hk])

lemma Gc_half (c : ℝ) (hc : 0 < c) : Gc k (c / 2) = Real.sqrt 2 ^ (k * k) * Gc k c := by
  unfold Gc
  have : π / (c / 2) = 2 * (π / c) := by field_simp
  rw [this, Real.sqrt_mul (by norm_num), mul_pow]
  ring

lemma Gc_ge (hk : 3 ≤ k) (c : ℝ) : Real.sqrt (π / c) ^ (k * k) ≤ Gc k c := by
  unfold Gc
  exact le_mul_of_one_le_left (by positivity)
    ((one_le_inv₀ (det_Tm_pos hk)).2 (det_Tm_le_one hk))

/-- Gaussian tail. -/
lemma tail_Qf (hk : 3 ≤ k) {c ρ : ℝ} (hc : 0 < c) :
    ∫ U in {U : Mat k | ρ ^ 2 ≤ sq U}, Real.exp (-c * Qf U) ≤
      Real.exp (-(c / 2 * hh k * ρ ^ 2)) * Real.sqrt 2 ^ (k * k) * Gc k c := by
  have hc2 : 0 < c / 2 := by linarith
  have ms : MeasurableSet {U : Mat k | ρ ^ 2 ≤ sq U} :=
    (isClosed_le continuous_const continuous_sq).measurableSet
  rw [mul_assoc, ← Gc_half c hc, ← integral_Qf hk, ← integral_const_mul]
  refine le_trans (setIntegral_mono_on (integrable_Qf hk hc).integrableOn
    ((integrable_Qf hk hc2).const_mul _).integrableOn ms fun U hU => ?_)
    (setIntegral_le_integral ((integrable_Qf hk hc2).const_mul _)
      (Filter.Eventually.of_forall fun U => by positivity))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : hh k * ρ ^ 2 ≤ Qf U :=
    (mul_le_mul_of_nonneg_left hU (hh_pos hk).le).trans (Qf_ge hk U)
  have := mul_le_mul_of_nonneg_left h1 hc2.le
  nlinarith

end

end OneFactorizations.GaussEstimate
