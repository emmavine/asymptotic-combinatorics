module

public import LatinSeq.Gauss.Representation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# The angular integral near the all-ones matrix

`x` has all its entries within `ρ` of `1`. For small angles `|per (x e^{iθ}) / per x|²` is at most
`exp (-λ Var)`, `Var` the variance of the phase under a uniform permutation, a quadratic form of determinant
`(m+1)^(-2m)` up to the factor `1/m`; for an angle larger than `r`, pairing `σ` with `σ ∘ (0 i)` gives a deficit.
-/

namespace LatinSeq.Gauss

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate (Mat tp per tot rsum csum R2 C2 sum_s sum_s2 card_two_values integral_exp_sq
  integrable_exp_sq continuous_sq)
open OneFactorizations.GaussEstimate renaming sq → fsq
open scoped Classical Nat

noncomputable section

variable {n m k : ℕ}

/-! ## The variance of the phase -/

/-- `m` times the variance of the phase under a uniform permutation. -/
def Qa (θ : Mat m) : ℝ := fsq θ - (R2 θ + C2 θ) / (m + 1) + tot θ ^ 2 / (m + 1) ^ 2

lemma sq_ext0 (θ : Mat m) : fsq (ext0 θ) = fsq θ := by
  unfold fsq
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ]

lemma tot_ext0 (θ : Mat m) : tot (ext0 θ) = tot θ := by
  unfold tot
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ]

lemma R2_ext0 (θ : Mat m) : R2 (ext0 θ) = R2 θ := by
  unfold R2 rsum
  simp [Fin.sum_univ_succ]

lemma C2_ext0 (θ : Mat m) : C2 (ext0 θ) = C2 θ := by
  unfold C2 csum
  simp [Fin.sum_univ_succ]

lemma sum_sq_diff {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∑ s, ∑ t, (a s - a t) ^ 2 = 2 * (Fintype.card ι * ∑ s, a s ^ 2 - (∑ s, a s) ^ 2) := by
  have e : ∀ s t, (a s - a t) ^ 2 = a s ^ 2 + a t ^ 2 - 2 * (a s * a t) := fun s t => by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

/-- The double sum of the squared differences of the phases. -/
lemma sum_ph_diff (hm : 1 ≤ m) (θ : Mat m) :
    ∑ σ : Perm (Fin (m + 1)), ∑ τ : Perm (Fin (m + 1)), (ph θ σ - ph θ τ) ^ 2 =
      ((m + 1) ! : ℝ) ^ 2 * (2 * (Qa θ / m)) := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have m1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [sum_sq_diff, Fintype.card_perm, Fintype.card_fin]
  have a := sum_s (k := m + 1) (by omega) (ext0 θ)
  have b := sum_s2 (k := m + 1) (by omega) (ext0 θ)
  unfold ph
  rw [a, b, sq_ext0, tot_ext0, R2_ext0, C2_ext0, Qa]
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  ring

/-! ## The square root of the form -/

/-- The scalar with `(1 - m c)² = 1 / (m + 1)`. -/
def cs (m : ℕ) : ℝ := (1 - (Real.sqrt (m + 1))⁻¹) / m

lemma one_sub_cs (hm : 1 ≤ m) : 1 - m * cs m = (Real.sqrt (m + 1))⁻¹ := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold cs
  field_simp
  ring

lemma cs_eq (hm : 1 ≤ m) : 2 * cs m - m * cs m ^ 2 = 1 / (m + 1) := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h := congrArg (· ^ 2) (one_sub_cs hm)
  simp only [inv_pow] at h
  rw [Real.sq_sqrt (by positivity)] at h
  have m1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have : m * (2 * cs m - m * cs m ^ 2) = m * (1 / (m + 1)) := by
    have e : (m : ℝ) * (1 / (m + 1)) = 1 - ((m : ℝ) + 1)⁻¹ := by field_simp; ring
    rw [e, ← h]; ring
  exact mul_left_cancel₀ m0 this

/-- `I - c J`. -/
def Bm (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + Matrix.replicateCol Unit (fun _ : Fin m => -cs m) * Matrix.replicateRow Unit (fun _ : Fin m => (1 : ℝ))

lemma Bm_apply (i j : Fin m) : Bm m i j = (if i = j then 1 else 0) - cs m := by
  unfold Bm
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
  simp
  ring

lemma det_Bm (hm : 1 ≤ m) : (Bm m).det = (Real.sqrt (m + 1))⁻¹ := by
  unfold Bm
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow, ← one_sub_cs hm]
  simp [dotProduct]
  ring

open scoped Kronecker in
/-- The matrix of the form on `Mat m`. -/
def Tk (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := Bm m ⊗ₖ Bm m

lemma det_Tk (hm : 1 ≤ m) : (Tk m).det = (((m : ℝ) + 1) ^ m)⁻¹ := by
  unfold Tk
  rw [Matrix.det_kronecker, det_Bm hm, Fintype.card_fin, inv_pow, ← mul_inv, ← mul_pow,
    Real.mul_self_sqrt (by positivity)]

lemma Tk_apply (θ : Mat m) (i j : Fin m) : Matrix.toLin' (Tk m) θ (i, j) =
    θ (i, j) - cs m * rsum θ i - cs m * csum θ j + cs m ^ 2 * tot θ := by
  rw [Matrix.toLin'_apply]
  unfold Matrix.mulVec dotProduct Tk
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Bm_apply]
  have e : ∀ i' j' : Fin m, ((if i = i' then (1 : ℝ) else 0) - cs m) * ((if j = j' then 1 else 0) - cs m) *
      θ (i', j') = (if i = i' then (if j = j' then θ (i', j') else 0) else 0) -
        cs m * (if i = i' then θ (i', j') else 0) - cs m * (if j = j' then θ (i', j') else 0) +
        cs m ^ 2 * θ (i', j') := by
    intro i' j'
    split_ifs <;> ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have h1 : ∑ i', ∑ j', (if i = i' then (if j = j' then θ (i', j') else 0) else 0) = θ (i, j) := by
    rw [sum_eq_single i (fun b _ hb => by simp [hb.symm]) (by simp)]
    simp
  have h2 : ∑ i', ∑ j', (if i = i' then θ (i', j') else 0) = rsum θ i := by
    rw [sum_eq_single i (fun b _ hb => by simp [hb.symm]) (by simp)]
    simp [rsum]
  have h3 : ∑ i', ∑ j', (if j = j' then θ (i', j') else 0) = csum θ j := by
    simp [csum]
  have h4 : ∑ i', ∑ j', θ (i', j') = tot θ := (Fintype.sum_prod_type _).symm
  rw [h1, h2, h3, h4]

lemma sq_Tk (hm : 1 ≤ m) (θ : Mat m) : fsq (Matrix.toLin' (Tk m) θ) = Qa θ := by
  have m1 : (m : ℝ) + 1 ≠ 0 := by positivity
  set c := cs m with hc
  have hh := cs_eq hm
  rw [← hc] at hh
  have e1 : fsq (Matrix.toLin' (Tk m) θ) = ∑ i, ∑ j,
      (θ (i, j) ^ 2 + (c ^ 2 * rsum θ i ^ 2 - 2 * c * (rsum θ i * θ (i, j))) +
        (c ^ 2 * csum θ j ^ 2 - 2 * c * (csum θ j * θ (i, j))) +
        (2 * c ^ 2 * (rsum θ i * csum θ j) + 2 * c ^ 2 * tot θ * θ (i, j) -
          2 * c ^ 3 * tot θ * rsum θ i - 2 * c ^ 3 * tot θ * csum θ j + c ^ 4 * tot θ ^ 2)) := by
    unfold fsq
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Tk_apply]; ring
  have s1 : ∑ i, ∑ j, θ (i, j) ^ 2 = fsq θ := (Fintype.sum_prod_type fun p => θ p ^ 2).symm
  have s2 : ∑ i : Fin m, ∑ _j : Fin m, rsum θ i ^ 2 = m * R2 θ := by
    simp [R2, mul_sum]
  have s3 : ∑ i, ∑ j, rsum θ i * θ (i, j) = R2 θ := by
    unfold R2
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, pow_two]; rfl
  have s4 : ∑ _i : Fin m, ∑ j : Fin m, csum θ j ^ 2 = m * C2 θ := by
    simp [C2]
  have s5 : ∑ i, ∑ j, csum θ j * θ (i, j) = C2 θ := by
    unfold C2
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, pow_two]; rfl
  have t1 : ∑ i, rsum θ i = tot θ := (Fintype.sum_prod_type _).symm
  have t2 : ∑ j, csum θ j = tot θ := (Fintype.sum_prod_type_right _).symm
  have s6 : ∑ i, ∑ j, rsum θ i * csum θ j = tot θ ^ 2 := by
    rw [← sum_mul_sum, t1, t2, pow_two]
  have s7 : ∑ i, ∑ j, θ (i, j) = tot θ := (Fintype.sum_prod_type _).symm
  have s8 : ∑ i : Fin m, ∑ _j : Fin m, rsum θ i = m * tot θ := by
    rw [← t1]; simp [mul_sum]
  have s9 : ∑ _i : Fin m, ∑ j : Fin m, csum θ j = m * tot θ := by
    rw [← t2]; simp
  rw [e1]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, s1, s2, s3, s4, s5, s6, s7, s8, s9]
  have s3' : ∑ i, rsum θ i * ∑ j, θ (i, j) = R2 θ := by
    rw [← s3]; exact sum_congr rfl fun i _ => mul_sum _ _ _
  have s6' : ∑ i, rsum θ i * ∑ j, csum θ j = tot θ ^ 2 := by
    rw [← s6]; exact sum_congr rfl fun i _ => mul_sum _ _ _
  simp only [s3', s6', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have g1 : 1 / ((m : ℝ) + 1) ^ 2 = (2 * c - m * c ^ 2) ^ 2 := by rw [hh, div_pow, one_pow]
  unfold Qa
  rw [show (R2 θ + C2 θ) / ((m : ℝ) + 1) = (R2 θ + C2 θ) * (1 / (m + 1)) by ring,
    show tot θ ^ 2 / ((m : ℝ) + 1) ^ 2 = tot θ ^ 2 * (1 / (m + 1) ^ 2) by ring, g1, ← hh]
  ring

/-- The Gaussian integral of the angular form. -/
lemma integral_Qa (hm : 1 ≤ m) (c : ℝ) :
    ∫ θ : Mat m, Real.exp (-c * Qa θ) = ((m : ℝ) + 1) ^ m * Real.sqrt (Real.pi / c) ^ (m * m) := by
  have d0 : 0 < (Tk m).det := by rw [det_Tk hm]; positivity
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi d0.ne'
  have me : Measurable (Matrix.toLin' (Tk m)) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have c2 : Continuous fun x : Mat m => Real.exp (-c * fsq x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_sq)
  have e := integral_map (μ := (volume : Measure (Mat m))) me.aemeasurable
    (f := fun x : Mat m => Real.exp (-c * fsq x)) c2.aestronglyMeasurable
  rw [h, integral_smul_measure, integral_exp_sq, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.2 d0), smul_eq_mul, det_Tk hm, inv_inv] at e
  rw [e]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ => by
    change _ = Real.exp (-c * fsq (Matrix.toLin' (Tk m) θ))
    rw [sq_Tk hm])

lemma integrable_Qa (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) : Integrable fun θ : Mat m => Real.exp (-c * Qa θ) := by
  have d0 : 0 < (Tk m).det := by rw [det_Tk hm]; positivity
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi d0.ne'
  have me : Measurable (Matrix.toLin' (Tk m)) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have c2 : Continuous fun x : Mat m => Real.exp (-c * fsq x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_sq)
  have i1 : Integrable (fun x : Mat m => Real.exp (-c * fsq x)) (Measure.map (Matrix.toLin' (Tk m)) volume) := by
    rw [h]
    exact (integrable_exp_sq hc).smul_measure ENNReal.ofReal_ne_top
  have i2 := (integrable_map_measure c2.aestronglyMeasurable me.aemeasurable).1 i1
  refine i2.congr (Filter.Eventually.of_forall fun θ => ?_)
  change Real.exp (-c * fsq (Matrix.toLin' (Tk m) θ)) = _
  rw [sq_Tk hm]

end

end LatinSeq.Gauss
