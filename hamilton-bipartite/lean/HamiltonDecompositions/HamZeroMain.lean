module

public import HamiltonDecompositions.HamZeroStep
public import HamiltonDecompositions.HamZeroSaddle

/-!
# `clusterStep` and `zeroFree`
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Filter Matrix Metric
open OneFactorizations (regs Ymat)
open OneFactorizations.ClusterExpansion (haf E mom gs hs us beta beta_nonneg beta_succ Bd Adm conv hs_bound
  bd_of_norm mkSetup row_pow row_le_norm expand mk_us der der_us)
open TwoFactorizations (bsize NormBound edgePairs pdens Ym norm_Ym det_log E_diff Ymat_row_zero)
open HamiltonDecompositions.HamZero
open scoped Classical Topology Matrix.Norms.L2Operator

noncomputable section

/-! ## The norms of the coefficient sequences -/

section Seq

variable {ρ : ℝ}

lemma sqrt_fac_pos' (m : ℕ) : 0 < Real.sqrt m.factorial :=
  Real.sqrt_pos.2 (by exact_mod_cast m.factorial_pos)

lemma tm_hs_le (hρ : 0 ≤ ρ) (m : ℕ) : tm ρ hs m ≤ (4 * ρ) ^ m := by
  unfold tm beta
  have h := sqrt_fac_pos' m
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs_bound m)
    (by positivity)) (by positivity)).trans_eq ?_
  rw [show (4 : ℝ) * ρ = 2 * ρ * 2 by ring, mul_pow, mul_pow]
  field_simp

lemma nb_of_le {f : ℕ → ℂ} (hρ : 0 ≤ ρ) (C x : ℝ) (hC : 0 ≤ C) (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2)
    (h : ∀ m, tm ρ f m ≤ C * x ^ m) : Nb ρ f (2 * C) := by
  have hg := summable_geometric_of_lt_one hx (by linarith)
  have hs : Summable (tm ρ f) := Summable.of_nonneg_of_le (tm_nonneg hρ f) h (hg.mul_left C)
  refine ⟨hs, (hs.tsum_le_tsum h (hg.mul_left C)).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hx (by linarith), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [inv_le_comm₀ (by linarith) two_pos]
  linarith

lemma nb_hs (hρ : 0 ≤ ρ) (h : ρ ≤ 1 / 64) : Nb ρ hs 2 := by
  have := nb_of_le (f := hs) hρ 1 (4 * ρ) zero_le_one (by positivity) (by linarith)
    fun m => by rw [one_mul]; exact tm_hs_le hρ m
  simpa using this

lemma nat_succ_le_two_pow (m : ℕ) : (m : ℝ) + 1 ≤ 2 ^ m := by
  exact_mod_cast (Nat.lt_two_pow_self : m < 2 ^ m)

lemma nb_dhs (hρ : 0 ≤ ρ) (h : ρ ≤ 1 / 64) : Nb ρ (der hs) 4 := by
  have key : ∀ m, tm ρ (der hs) m ≤ 2 * (8 * ρ) ^ m := by
    intro m
    have h1 : ‖der hs m‖ = ((m : ℝ) + 1) * ‖hs (m + 1)‖ := by
      have e : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      change ‖((m : ℂ) + 1) * hs (m + 1)‖ = _
      rw [norm_mul, e, Complex.norm_natCast]
      push_cast; ring
    have h2 : ‖hs (m + 1)‖ * beta ρ m ≤ 2 ^ (m + 1) * ρ ^ m := by
      unfold beta
      have a := sqrt_fac_pos' m
      have b := sqrt_fac_pos' (m + 1)
      have c : Real.sqrt m.factorial ≤ Real.sqrt (m + 1).factorial :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))
      refine (mul_le_mul_of_nonneg_right (hs_bound (m + 1)) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ b]
      have := mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ 2 ^ (m + 1) * ρ ^ m by positivity)
      linear_combination this
    have h3 := nat_succ_le_two_pow m
    unfold tm
    rw [h1]
    calc ((m : ℝ) + 1) * ‖hs (m + 1)‖ * beta ρ m * 2 ^ m
        = ((m : ℝ) + 1) * (‖hs (m + 1)‖ * beta ρ m) * 2 ^ m := by ring
      _ ≤ 2 ^ m * (2 ^ (m + 1) * ρ ^ m) * 2 ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 (mul_nonneg (norm_nonneg _) (beta_nonneg hρ _))
            (by positivity)) (by positivity)
      _ = 2 * (8 * ρ) ^ m := by
          rw [show (8 : ℝ) * ρ = 2 * 2 * 2 * ρ by ring, mul_pow, mul_pow, mul_pow, pow_succ]; ring
  have := nb_of_le (f := der hs) hρ 2 (8 * ρ) zero_le_two (by positivity) (by linarith) key
  norm_num at this
  exact this

lemma adm_ddhs (hρ : 0 ≤ ρ) (h : ρ ≤ 1 / 64) : Adm ρ (der (der hs)) := by
  have hg := (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 8 * ρ by positivity) (by linarith)).mul_left 8
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (beta_nonneg hρ _)) (fun m => ?_) hg
  have h1 : ‖der (der hs) m‖ = ((m : ℝ) + 1) * (((m : ℝ) + 2) * ‖hs (m + 2)‖) := by
    have e1 : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    have e2 : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    change ‖((m : ℂ) + 1) * ((((m + 1 : ℕ) : ℂ) + 1) * hs (m + 1 + 1))‖ = _
    rw [e2, e1, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    push_cast; ring
  have h2 : ‖hs (m + 2)‖ * beta ρ m ≤ 2 ^ (m + 2) * ρ ^ m := by
    unfold beta
    have b := sqrt_fac_pos' (m + 2)
    have c : Real.sqrt m.factorial ≤ Real.sqrt (m + 2).factorial :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le (show m ≤ m + 2 by omega))
    refine (mul_le_mul_of_nonneg_right (hs_bound (m + 2)) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ b]
    have := mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ 2 ^ (m + 2) * ρ ^ m by positivity)
    linear_combination this
  have h3 := nat_succ_le_two_pow m
  have h4 : (m : ℝ) + 2 ≤ 2 * 2 ^ m := by
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    linarith
  rw [h1]
  calc ((m : ℝ) + 1) * (((m : ℝ) + 2) * ‖hs (m + 2)‖) * beta ρ m
      = (((m : ℝ) + 1) * ((m : ℝ) + 2)) * (‖hs (m + 2)‖ * beta ρ m) := by ring
    _ ≤ (2 ^ m * (2 * 2 ^ m)) * (2 ^ (m + 2) * ρ ^ m) :=
        mul_le_mul (mul_le_mul h3 h4 (by positivity) (by positivity)) h2
          (mul_nonneg (norm_nonneg _) (beta_nonneg hρ _)) (by positivity)
    _ = 8 * (8 * ρ) ^ m := by
        rw [show (8 : ℝ) * ρ = 2 * 2 * 2 * ρ by ring, mul_pow, mul_pow, mul_pow, pow_add]; ring

lemma us_sub_hs_succ (m : ℕ) : us (m + 1) - hs (m + 1) = hs m := by
  have h := congrArg (PowerSeries.coeff (m + 1)) mk_us
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mk] at h
  rw [h]
  ring

lemma nb_v (hρ : 0 ≤ ρ) (h : ρ ≤ 1 / 64) : Nb ρ (fun m => us m - hs m) (4 * ρ) := by
  set f : ℕ → ℂ := fun m => us m - hs m with hf
  have h0 : tm ρ f 0 = 0 := by simp [tm, hf, us, hs]
  have key : ∀ m, tm ρ f (m + 1) ≤ 2 * ρ * (8 * ρ) ^ m := by
    intro m
    have e : f (m + 1) = hs m := us_sub_hs_succ m
    have e2 : tm ρ f (m + 1) = 2 * ρ * (Real.sqrt (m + 1) * tm ρ hs m) := by
      unfold tm
      rw [e, beta_succ, pow_succ]
      ring
    have h1 : Real.sqrt (m + 1) ≤ 2 ^ m := by
      refine le_trans ?_ (nat_succ_le_two_pow m)
      rw [Real.sqrt_le_left (by positivity)]
      exact le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) two_ne_zero
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul h1 (tm_hs_le hρ m) (tm_nonneg hρ _ _) (by positivity)).trans_eq ?_
    rw [← mul_pow]; congr 1; ring
  have hg := (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 8 * ρ by positivity) (by linarith)).mul_left (2 * ρ)
  have h1 : Summable fun m => tm ρ f (m + 1) :=
    Summable.of_nonneg_of_le (fun m => tm_nonneg hρ _ _) key hg
  have hs1 : Summable (tm ρ f) := (summable_nat_add_iff 1).1 h1
  refine ⟨hs1, ?_⟩
  rw [hs1.tsum_eq_zero_add, h0, zero_add]
  refine (h1.tsum_le_tsum key hg).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  have : (1 - 8 * ρ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)

end Seq

/-! ## The matrices -/

section Mat

variable {M : ℕ}

lemma entry_le_norm (A : Matrix (Fin M) (Fin M) ℂ) (a b : Fin M) : ‖A a b‖ ≤ ‖A‖ := by
  have h1 := l2_opNorm_mulVec A (EuclideanSpace.single b (1 : ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h1
  refine le_trans ?_ h1
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ a)
  simp

/-- `(1 + z A)⁻¹ z A`. -/
def gz (A : Matrix (Fin M) (Fin M) ℂ) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ := Ring.inverse (1 + z • A) * (z • A)

variable (A : Matrix (Fin M) (Fin M) ℂ) {z : ℂ} {w : ℝ}

lemma unit_one_add (h : ‖z • A‖ ≤ w) (hw : w ≤ 1 / 2) : IsUnit (1 + z • A) := by
  have h' : ‖-(z • A)‖ < 1 := by rw [norm_neg]; linarith
  have := isUnit_one_sub_of_norm_lt_one h'
  rwa [sub_neg_eq_add] at this

lemma gz_eq (h : ‖z • A‖ ≤ w) (hw : w ≤ 1 / 2) : (1 + z • A) * gz A z = z • A := by
  unfold gz
  exact Ring.mul_inverse_cancel_left _ _ (unit_one_add A h hw)

lemma norm_gz (h : ‖z • A‖ ≤ w) (hw : w ≤ 1 / 2) : ‖gz A z‖ ≤ 2 * w := by
  have h1 : gz A z = z • A - (z • A) * gz A z := by
    have := gz_eq A h hw
    rw [add_mul, one_mul] at this
    exact eq_sub_of_add_eq this
  have h2 : ‖gz A z‖ ≤ w + w * ‖gz A z‖ := by
    conv_lhs => rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add h
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))))
  have h3 := mul_le_mul_of_nonneg_right hw (norm_nonneg (gz A z))
  linarith

lemma gz_symm (hA : Aᵀ = A) (h : ‖z • A‖ ≤ w) (hw : w ≤ 1 / 2) : (gz A z)ᵀ = gz A z := by
  have h1 := gz_eq A h hw
  have hs : (z • A)ᵀ = z • A := by rw [transpose_smul, hA]
  have h2 : (gz A z)ᵀ * (1 + z • A) = z • A := by
    have hs1 : (1 + z • A)ᵀ = 1 + z • A := by rw [transpose_add, transpose_one, hs]
    calc (gz A z)ᵀ * (1 + z • A) = (gz A z)ᵀ * (1 + z • A)ᵀ := by rw [hs1]
      _ = ((1 + z • A) * gz A z)ᵀ := (transpose_mul _ _).symm
      _ = z • A := by rw [h1, hs]
  have h3 : (1 + z • A) * (z • A) = (z • A) * (1 + z • A) := by
    rw [add_mul, mul_add, one_mul, mul_one]
  have h4 : gz A z * (1 + z • A) = z • A := by
    apply (unit_one_add A h hw).mul_left_cancel
    rw [← mul_assoc, h1, h3]
  exact (unit_one_add A h hw).mul_right_cancel (h2.trans h4.symm)

/-- The rows of `gz`, by the Neumann expansion. -/
lemma row_gz (h : ‖z • A‖ ≤ w) (hw : w ≤ 1 / 2) {T : ℝ} (hT : 1 ≤ T) (hrow : ∀ a, ∑ b, ‖(z • A) a b‖ ≤ T)
    (K : ℕ) (a : Fin M) : ∑ b, ‖gz A z a b‖ ≤ K * T ^ K + Real.sqrt M * (2 * w ^ (K + 1)) := by
  have hw0 : 0 ≤ w := (norm_nonneg _).trans h
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  set Ω := z • A with hΩ
  have h1 : gz A z = Ω + (-Ω) * gz A z := by
    have := gz_eq A h hw
    rw [add_mul, one_mul] at this
    rw [neg_mul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq this
  have h2 := expand Ω (gz A z) h1 K
  have hneg : ∀ a, ∑ b, ‖(-Ω) a b‖ ≤ T := fun a => by simpa using hrow a
  have hsum : ∑ b, ‖(∑ i ∈ range K, (-Ω) ^ i * Ω) a b‖ ≤ K * T ^ K := by
    have h3 : ∑ b, ‖(∑ i ∈ range K, (-Ω) ^ i * Ω) a b‖ ≤ ∑ i ∈ range K, ∑ b, ‖((-Ω) ^ i * Ω) a b‖ := by
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      rw [Matrix.sum_apply]
      exact norm_sum_le _ _
    refine h3.trans ((sum_le_sum (g := fun _ => T ^ K) fun i hi => ?_).trans_eq ?_)
    · exact (row_pow (-Ω) Ω hT0 hneg hrow i a).trans (pow_le_pow_right₀ hT (mem_range.1 hi))
    · rw [sum_const, card_range, nsmul_eq_mul]
  have htail : ∑ b, ‖((-Ω) ^ K * gz A z) a b‖ ≤ Real.sqrt M * (2 * w ^ (K + 1)) := by
    refine (row_le_norm _ a).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have hp : ‖(-Ω) ^ K‖ ≤ w ^ K := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · subst hK
        rw [pow_zero, pow_zero]
        rcases isEmpty_or_nonempty (Fin M) with he | he
        · have : (1 : Matrix (Fin M) (Fin M) ℂ) = 0 := Subsingleton.elim _ _
          rw [this, norm_zero]; exact zero_le_one
        · exact norm_one.le
      · exact (norm_pow_le' _ hK).trans (pow_le_pow_left₀ (norm_nonneg _) (by rwa [norm_neg]) _)
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul hp (norm_gz A h hw) (norm_nonneg _) (pow_nonneg hw0 _)).trans_eq ?_
    rw [pow_succ]; ring
  have h4 : ∑ b, ‖gz A z a b‖ ≤ ∑ b, ‖(∑ i ∈ range K, (-Ω) ^ i * Ω) a b‖ +
      ∑ b, ‖((-Ω) ^ K * gz A z) a b‖ := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    conv_lhs => rw [h2]
    rw [Matrix.add_apply]
    exact norm_add_le _ _
  exact h4.trans (add_le_add hsum htail)

lemma diff_gz_entry {U : Set ℂ} (hU : ∀ z ∈ U, ‖z • A‖ ≤ w) (hw : w ≤ 1 / 2) (a b : Fin M) :
    DifferentiableOn ℂ (fun z => gz A z a b) U := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hA : DifferentiableAt ℂ (fun z : ℂ => 1 + z • A) z := (differentiableAt_id.smul_const A).const_add 1
  have hinv : DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 + z • A)) z := by
    have hi : DifferentiableAt ℂ Ring.inverse (1 + z • A) :=
      differentiableAt_inverse (𝕜 := ℂ) (unit_one_add A (hU z hz) hw)
    exact DifferentiableAt.comp (f := fun z : ℂ => 1 + z • A) z hi hA
  have h : DifferentiableAt ℂ (gz A) z := hinv.mul (differentiableAt_id.smul_const A)
  exact ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.differentiableAt).comp z h

/-- A holomorphic logarithm of `det (1 - z B)` for a Hermitian `B`. -/
lemma det_one_sub (B : Matrix (Fin M) (Fin M) ℂ) (hB : B.IsHermitian) {β0 R : ℝ} (hβ : ‖B‖ ≤ β0)
    (hR : R * β0 ≤ 1 / 2) :
    ∃ l : ℂ → ℂ, (∀ z : ℂ, ‖z‖ < R → DifferentiableAt ℂ l z ∧ (1 - z • B).det = Complex.exp (l z) ∧
      ‖l z‖ ≤ 3 / 2 * M * (R * β0)) := by
  set ev : Fin M → ℝ := hB.eigenvalues with hev
  have hβ0 : 0 ≤ β0 := (norm_nonneg _).trans hβ
  have hevn : ∀ i, ‖(ev i : ℂ)‖ ≤ β0 := by
    intro i
    have h1 := l2_opNorm_mulVec B (hB.eigenvectorBasis i)
    have h2 : (EuclideanSpace.equiv (Fin M) ℂ).symm (B *ᵥ ⇑(hB.eigenvectorBasis i)) =
        (ev i : ℂ) • hB.eigenvectorBasis i := by
      rw [hB.mulVec_eigenvectorBasis i]
      ext a
      simp [hev]
    have h3 : ‖hB.eigenvectorBasis i‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
    rw [h2, norm_smul, h3, mul_one, mul_one] at h1
    exact h1.trans hβ
  have hsmall : ∀ z : ℂ, ‖z‖ < R → ∀ i, ‖-(z * ev i)‖ ≤ R * β0 := by
    intro z hz i
    rw [norm_neg, norm_mul]
    exact mul_le_mul hz.le (hevn i) (norm_nonneg _) ((norm_nonneg _).trans hz.le)
  have hdet : ∀ z : ℂ, (1 - z • B).det = ∏ i, (1 - z * ev i) := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have h1 : 1 - z • B = z • (scalar (Fin M) z⁻¹ - B) := by
      rw [smul_sub]
      congr 1
      ext a b
      by_cases hab : a = b
      · subst hab; simp [scalar_apply, hz]
      · simp [scalar_apply, hab]
    rw [h1, det_smul, ← eval_charpoly, hB.charpoly_eq, Polynomial.eval_prod, Fintype.card_fin]
    have e : ∀ i, z * (z⁻¹ - (ev i : ℂ)) = 1 - z * ev i := fun i => by
      rw [mul_sub, mul_inv_cancel₀ hz]
    rw [← prod_congr rfl fun i _ => e i, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rfl
  refine ⟨fun z => ∑ i, Complex.log (1 - z * ev i), fun z hz => ?_⟩
  have hslit : ∀ i, (1 - z * ev i : ℂ) ∈ Complex.slitPlane := by
    intro i
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt ((hsmall z hz i).trans hR) (by norm_num))
  have hne : ∀ i, (1 - z * ev i : ℂ) ≠ 0 := fun i => Complex.slitPlane_ne_zero (hslit i)
  refine ⟨?_, ?_, ?_⟩
  · refine DifferentiableAt.fun_sum fun i _ => ?_
    have h : DifferentiableAt ℂ (fun z : ℂ => 1 - z * ev i) z := by fun_prop
    exact h.clog (hslit i)
  · rw [hdet, Complex.exp_sum]
    exact prod_congr rfl fun i _ => (Complex.exp_log (hne i)).symm
  · have h1 : ∀ i, ‖Complex.log (1 - z * ev i)‖ ≤ 3 / 2 * (R * β0) := by
      intro i
      have h := hsmall z hz i
      have h2 := Complex.norm_log_one_add_half_le_self (h.trans hR)
      rw [← sub_eq_add_neg] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left h (by norm_num))
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h1 i).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Mat

/-! ## The cluster estimate -/

/-- The smallness conditions, for large `j`. -/
lemma smallness (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ j : ℕ in atTop,
    1 ≤ (j : ℝ) ∧ 4 * (j : ℝ) ^ (2 * etaZ - 1 / 3) ≤ 1 / 12 ∧
    Real.sqrt (6 * (4 * (j : ℝ) ^ (2 * etaZ - 1 / 3))) ≤ 1 / 64 ∧
    2 ^ 201 * (j : ℝ) ^ 200 * (2 * (4 * (j : ℝ) ^ (2 * etaZ - 1 / 3)) ^ 1001) ≤ 1 ∧
    540 * (1000 * (4 * (j : ℝ) ^ (2 * etaZ)) ^ 1000 + 1) *
      Real.sqrt (6 * (4 * (j : ℝ) ^ (2 * etaZ - 1 / 3))) ≤ 1 ∧
    4 * (4 * (j : ℝ) ^ (2 * etaZ - 1 / 3)) +
      1200 * Real.sqrt (6 * (4 * (j : ℝ) ^ (2 * etaZ - 1 / 3))) ^ 3 ≤ δ := by
  have lim : ∀ (c a : ℝ), a < 0 → Tendsto (fun j : ℕ => c * (j : ℝ) ^ a) atTop (𝓝 0) := by
    intro c a ha
    have h := (tendsto_rpow_neg_atTop (y := -a) (by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using h.const_mul c
  set a : ℝ := 2 * etaZ - 1 / 3 with ha
  have ha0 : a < 0 := by rw [ha]; norm_num [etaZ]
  have hw := lim 4 a ha0
  have hρ : Tendsto (fun j : ℕ => Real.sqrt (6 * (4 * (j : ℝ) ^ a))) atTop (𝓝 0) := by
    have := (hw.const_mul 6).sqrt
    simpa using this
  have hsq : ∀ j : ℕ, 1 ≤ (j : ℝ) → Real.sqrt (6 * (4 * (j : ℝ) ^ a)) = Real.sqrt 24 * (j : ℝ) ^ (a / 2) := by
    intro j hj
    have hj0 : (0 : ℝ) ≤ j := by linarith
    rw [← mul_assoc, show (6 : ℝ) * 4 = 24 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_eq_rpow ((j : ℝ) ^ a), ← Real.rpow_mul hj0]
    ring_nf
  have hpow : ∀ (j : ℕ), 1 ≤ (j : ℝ) → ∀ (b : ℝ) (k : ℕ), ((j : ℝ) ^ b) ^ k = (j : ℝ) ^ (b * k) := by
    intro j hj b k
    rw [Real.rpow_mul_natCast (by linarith)]
  have h1 : ∀ᶠ j : ℕ in atTop, 1 ≤ (j : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1
  have h4 : ∀ᶠ j : ℕ in atTop, 2 ^ 201 * (j : ℝ) ^ 200 * (2 * (4 * (j : ℝ) ^ a) ^ 1001) ≤ 1 := by
    have hb : 200 + a * 1001 < 0 := by rw [ha]; norm_num [etaZ]
    have h := (lim (2 ^ 201 * 2 * 4 ^ 1001) _ hb).eventually_le_const zero_lt_one
    filter_upwards [h, h1] with j h hj
    have hj0 : (0 : ℝ) < j := by linarith
    refine le_trans (le_of_eq ?_) h
    have e : (j : ℝ) ^ (200 + a * 1001) = (j : ℝ) ^ 200 * ((j : ℝ) ^ a) ^ 1001 := by
      rw [Real.rpow_add hj0, hpow j hj a 1001]
      norm_num
    rw [e, mul_pow (4 : ℝ)]
    ring
  have h5 : ∀ᶠ j : ℕ in atTop, 540 * (1000 * (4 * (j : ℝ) ^ (2 * etaZ)) ^ 1000 + 1) *
      Real.sqrt (6 * (4 * (j : ℝ) ^ a)) ≤ 1 := by
    have hb : 2 * etaZ * 1000 + a / 2 < 0 := by rw [ha]; norm_num [etaZ]
    have t1 := lim (540 * 1000 * 4 ^ 1000 * Real.sqrt 24) _ hb
    have t2 := hρ.const_mul 540
    rw [mul_zero] at t2
    have h := (t1.add t2).eventually_le_const (show (0 : ℝ) + 0 < 1 by norm_num)
    filter_upwards [h, h1] with j h hj
    have hj0 : (0 : ℝ) < j := by linarith
    refine le_trans (le_of_eq ?_) h
    have e : (j : ℝ) ^ (2 * etaZ * 1000 + a / 2) = ((j : ℝ) ^ (2 * etaZ)) ^ 1000 * (j : ℝ) ^ (a / 2) := by
      rw [Real.rpow_add hj0, hpow j hj (2 * etaZ) 1000]
      norm_num
    rw [e, hsq j hj, mul_pow (4 : ℝ)]
    ring
  have h6 : ∀ᶠ j : ℕ in atTop, 4 * (4 * (j : ℝ) ^ a) +
      1200 * Real.sqrt (6 * (4 * (j : ℝ) ^ a)) ^ 3 ≤ δ := by
    have t := (hw.const_mul 4).add ((hρ.pow 3).const_mul 1200)
    refine t.eventually_le_const ?_
    simpa using hδ
  filter_upwards [h1, hw.eventually_le_const (show (0 : ℝ) < 1 / 12 by norm_num),
    hρ.eventually_le_const (show (0 : ℝ) < 1 / 64 by norm_num), h4, h5, h6] with j a1 a2 a3 a4 a5 a6
  exact ⟨a1, a2, a3, a4, a5, a6⟩

theorem clusterStep : ClusterStep := by
  intro δ hδ
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (smallness δ hδ)
  filter_upwards [TwoFactorizations.tendsto_bsize.eventually_ge_atTop (max J 1),
    eventually_ge_atTop 1] with n hbn hn1 j hj hjn G hG hNB
  obtain ⟨hj1, hw12, hρ64, htl, hLρ, hfin⟩ := hJ j ((le_max_left _ _).trans (hbn.trans hj))
  have hj0 : (0 : ℝ) < j := by linarith
  have hjpos : 0 < j := by exact_mod_cast hj0
  let N := 2 * n + 1
  have hN : N = 2 * n + 1 := rfl
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set p := pdens n j with hp
  set w : ℝ := 4 * (j : ℝ) ^ (2 * etaZ - 1 / 3) with hw
  set ρ : ℝ := Real.sqrt (6 * w) with hρ
  set T : ℝ := 4 * (j : ℝ) ^ (2 * etaZ) with hT
  set R : ℝ := 2 * (j : ℝ) ^ (2 * etaZ) with hR
  set β0 : ℝ := 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) with hβ0d
  set Lb : ℝ := 1000 * T ^ 1000 + 1 with hLb
  have hw0 : 0 < w := by positivity
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hρsq : ρ ^ 2 = 6 * w := Real.sq_sqrt (by linarith)
  have hR0 : 0 < R := by positivity
  have hRβ : R * β0 = w := by
    rw [hR, hβ0d, hw, sub_eq_add_neg, Real.rpow_add hj0]; ring
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (j : ℝ) ^ (2 * etaZ) := Real.one_le_rpow hj1 (by norm_num [etaZ])
    rw [hT]; linarith
  have hLb0 : 0 ≤ Lb := by positivity
  -- the matrix `B`
  set B : Matrix (Fin N) (Fin N) ℂ := Matrix.of (Bm G p) with hB
  have hBa : ∀ a b, B a b = ((Ymat G p a b / N : ℝ) : ℂ) := fun a b => rfl
  have hYs : ∀ a b, Ymat G p a b = Ymat G p b a := OneFactorizations.ClusterExpansion.Ymat_symm G p
  have hBs : ∀ a b, B a b = B b a := fun a b => by rw [hBa, hBa, hYs]
  have hBd : ∀ a, B a a = 0 := fun a => by simp [hBa, Ymat]
  have hBr : ∀ a, ∑ b, B a b = 0 := by
    intro a
    have h := Ymat_row_zero hjpos hjn hG a
    rw [← hp] at h
    simp only [hBa]
    rw [← Complex.ofReal_sum, ← sum_div, h, zero_div, Complex.ofReal_zero]
  have hBt : Bᵀ = B := by
    ext a b
    exact hBs b a
  have hBh : B.IsHermitian := by
    ext a b
    rw [conjTranspose_apply, hBa, hBa, hYs]
    exact Complex.conj_ofReal _
  have hBn : ‖B‖ ≤ β0 := by
    have e : B = ((N : ℂ))⁻¹ • Ym G p := by
      ext a b
      rw [hBa, Matrix.smul_apply, smul_eq_mul]
      change _ = (N : ℂ)⁻¹ * (Ymat G p a b : ℂ)
      push_cast
      ring
    refine (le_of_eq (congrArg norm e)).trans ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN0]
    exact (norm_Ym G hNB).trans_eq (by rw [hβ0d, hN]; push_cast; ring)
  have hBrow : ∀ a, ∑ b, ‖B a b‖ ≤ 2 := by
    intro a
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpinv : p⁻¹ = (n : ℝ) / j := by rw [hp]; unfold TwoFactorizations.pdens; rw [inv_div]
    have hdeg : (univ.filter (G.Adj a)).card = 2 * j := by
      have := (TwoFactorizations.mem_regs.1 hG) a
      convert this
    have h1 : ∀ b, ‖B a b‖ ≤ ((if G.Adj a b then (n : ℝ) / j else 0) + 1) / N := by
      intro b
      rw [hBa, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hN0]
      refine div_le_div_of_nonneg_right ?_ hN0.le
      have hnj : (0 : ℝ) ≤ (n : ℝ) / j := by positivity
      unfold Ymat
      rw [hpinv]
      split_ifs
      · simp only [abs_zero]; linarith
      · simp only [abs_zero]; linarith
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    refine (sum_le_sum fun b _ => h1 b).trans ?_
    rw [← sum_div, div_le_iff₀ hN0, sum_add_distrib, ← sum_filter, sum_const, sum_const, hdeg, card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have e : ((2 * j : ℕ) : ℝ) * ((n : ℝ) / j) = 2 * n := by push_cast; field_simp
    rw [e]
    have : (N : ℝ) = 2 * n + 1 := by rw [hN]; push_cast; ring
    linarith
  set A : Matrix (Fin (N + N)) (Fin (N + N)) ℂ := W2 B with hA
  have hAt : Aᵀ = A := by
    ext a b
    exact W2_symm hBs b a
  have hAn : ‖A‖ ≤ β0 := (norm_W2 B).trans hBn
  have hW2s : ∀ z : ℂ, W2 (z • B) = z • A := fun z => by
    ext a b
    rw [hA, Matrix.smul_apply]
    induction a using site_ind <;> induction b using site_ind <;> simp
  have hzn : ∀ {M : ℕ} (C : Matrix (Fin M) (Fin M) ℂ), ‖C‖ ≤ β0 → ∀ z : ℂ, ‖z‖ < R → ‖z • C‖ ≤ w := by
    intro M C hC z hz
    rw [norm_smul, ← hRβ]
    exact mul_le_mul hz.le hC (norm_nonneg _) hR0.le
  have hzrow : ∀ z : ℂ, ‖z‖ < R → ∀ a, ∑ b, ‖(z • B) a b‖ ≤ T := by
    intro z hz a
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← mul_sum]
    refine (mul_le_mul hz.le (hBrow a) (sum_nonneg fun _ _ => norm_nonneg _) hR0.le).trans_eq ?_
    rw [hR, hT]; ring
  -- the row bounds
  have htail : ∀ d : ℕ, d ≤ N + N → Real.sqrt d * (2 * w ^ (1000 + 1)) ≤ 1 := by
    intro d hd
    have h1 : Real.sqrt d ≤ 2 ^ 201 * (j : ℝ) ^ 200 := by
      have h2 := TwoFactorizations.pow_le_of_bsize_le ((le_max_right _ _).trans hbn) hj 1
      rw [pow_one, mul_one] at h2
      have h3 : Real.sqrt d ≤ d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · simp [h]
        · have h4 : (1 : ℝ) ≤ d := by exact_mod_cast h
          rw [Real.sqrt_le_left (by linarith)]
          exact le_self_pow₀ h4 two_ne_zero
      refine h3.trans ?_
      have h5 : (d : ℝ) ≤ 2 * N := by
        rw [two_mul]; exact_mod_cast hd
      have e : (2 : ℝ) ^ 201 = 2 * 2 ^ 200 := by rw [pow_succ']
      rw [e, mul_assoc]
      exact h5.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans htl
  have hrowA : ∀ z : ℂ, ‖z‖ < R → ∀ a, ∑ b, ‖gz A z a b‖ ≤ Lb := by
    intro z hz a
    have h1 := row_gz A (hzn A hAn z hz) (by linarith) hT1 (fun a => by
      rw [← hW2s]; exact W2_row (hzrow z hz) a) 1000 a
    refine h1.trans ?_
    rw [hLb]
    exact add_le_add (by push_cast; exact le_rfl) (htail _ le_rfl)
  have hrowB : ∀ z : ℂ, ‖z‖ < R → ∀ a, ∑ b, ‖gz (-B) z a b‖ ≤ Lb := by
    intro z hz a
    have h1 := row_gz (-B) (hzn (-B) ((norm_neg B).le.trans hBn) z hz) (by linarith) hT1 (fun a => by
      simpa using hzrow z hz a) 1000 a
    refine h1.trans ?_
    rw [hLb]
    exact add_le_add (by push_cast; exact le_rfl) (htail _ (Nat.le_add_right _ _))
  -- the covariance, symmetrised outside the disc
  set Γ : ℂ → Fin (N + N) → Fin (N + N) → ℂ := fun z a b => (gz A z a b + gz A z b a) / 2 with hΓ
  set K : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => -gz (-B) z with hK
  have hΓs : ∀ z a b, Γ z a b = Γ z b a := fun z a b => by simp only [hΓ, add_comm]
  have hΓg : ∀ z : ℂ, ‖z‖ < R → Γ z = fun a b => gz A z a b := by
    intro z hz
    funext a b
    have h := gz_symm A hAt (hzn A hAn z hz) (by linarith)
    have : gz A z b a = gz A z a b := congrFun (congrFun h a) b
    simp only [hΓ, this, add_self_div_two]
  set δ2 : ℝ := 2 * w with hδ2
  have hδ20 : 0 < δ2 := by positivity
  have hρδ : Real.sqrt (Real.exp 1 * δ2) ≤ ρ := by
    rw [hρ]
    refine Real.sqrt_le_sqrt ?_
    have h := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hδ20.le
    rw [hδ2] at h ⊢
    linarith
  have hΓbd : ∀ z : ℂ, ‖z‖ < R → Bd (Γ z) δ2 := by
    intro z hz
    rw [hΓg z hz]
    exact bd_of_norm _ (norm_gz A (hzn A hAn z hz) (by linarith))
  have hLρ0 : 0 ≤ Lb * ρ := mul_nonneg hLb0 hρ0.le
  have hLρ' : 540 * (Lb * ρ) ≤ 1 := by rw [← mul_assoc]; exact hLρ
  have hρsmall : 256 * ρ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hρ0.le hρ64 2
    norm_num at this
    linarith
  have hρ3 : ρ ^ 3 ≤ (1 / 64) ^ 3 := pow_le_pow_left₀ hρ0.le hρ64 3
  have hwρ : δ2 = ρ ^ 2 / 3 := by rw [hδ2, hρsq]; ring
  -- the data of the cluster estimate
  have hS : ∀ z : ℂ, ‖z‖ < R → ∃ S : HSetup N, S.Γ = Γ z ∧ S.K = (fun a b => K z a b) ∧ S.u = us ∧ S.h = hs ∧ S.ρ = ρ ∧
      S.θ * S.U + S.θ + 2 * S.H * S.κ ≤ 800 * ρ ^ 3 := by
    intro z hz
    have hrow : ∀ c, ∑ d, ‖Γ z c d‖ ≤ Lb := fun c => by
      rw [hΓg z hz]; exact hrowA z hz c
    set S0 := mkSetup (Γ z) (hΓs z) δ2 ρ Lb (hΓbd z hz) hδ20 hρδ hρ0 (by linarith) hrow
      (by linarith) with hS0
    have hKle : ∀ a b, ‖K z a b‖ ≤ δ2 := fun a b => by
      refine (entry_le_norm _ a b).trans ?_
      rw [hK]
      dsimp only
      rw [norm_neg]
      exact norm_gz (-B) (hzn (-B) ((norm_neg B).le.trans hBn) z hz) (by linarith)
    have hKrow : ∀ a, ∑ b, ‖K z a b‖ ≤ Lb := fun a => by
      refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (hrowB z hz a)
      rw [hK]
      dsimp only
      rw [Matrix.neg_apply, norm_neg]
    have hdl : Summable fun m => ‖us m - (Pi.single 0 1 : ℕ → ℂ) m‖ * beta ρ m * 2 ^ m := by
      have h0 : Summable fun m => ‖(Pi.single 0 1 : ℕ → ℂ) m‖ * beta ρ m * 2 ^ m :=
        summable_of_ne_finset_zero (s := {0}) fun m hm => by
          rw [Pi.single_eq_of_ne (by simpa using hm), norm_zero, zero_mul, zero_mul]
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (mul_nonneg (norm_nonneg _)
        (beta_nonneg hρ0.le _)) (by positivity)) (fun m => ?_) (S0.u_sum.add h0)
      change _ ≤ ‖us m‖ * beta ρ m * 2 ^ m + ‖(Pi.single 0 1 : ℕ → ℂ) m‖ * beta ρ m * 2 ^ m
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
        (beta_nonneg hρ0.le _)) (by positivity)
    have hone : Nb ρ (fun m => us m - (Pi.single 0 1 : ℕ → ℂ) m) (256 * ρ ^ 3) := ⟨hdl, S0.u_small⟩
    have hu2 : Nb ρ us 2 := by
      refine ⟨S0.u_sum, ?_⟩
      set d : ℕ → ℂ := Pi.single 0 1 with hd
      have hd0 : ∀ m ∉ ({0} : Finset ℕ), tm ρ d m = 0 := fun m hm => by
        unfold tm
        rw [hd, Pi.single_eq_of_ne (by simpa using hm), norm_zero, zero_mul, zero_mul]
      have hds : Summable (tm ρ d) := summable_of_ne_finset_zero hd0
      have hdt : ∑' m, tm ρ d m = 1 := by
        rw [tsum_eq_sum hd0, sum_singleton]
        simp [tm, hd, OneFactorizations.ClusterExpansion.beta_zero]
      have hle : ∀ m, tm ρ us m ≤ tm ρ (fun m => us m - d m) m + tm ρ d m := fun m => by
        unfold tm
        rw [← add_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (beta_nonneg hρ0.le _)) (by positivity)
        have := norm_add_le (us m - d m) (d m)
        rwa [sub_add_cancel] at this
      have h1 : ∑' m, tm ρ us m ≤ ∑' m, tm ρ (fun m => us m - d m) m + ∑' m, tm ρ d m := by
        rw [← hone.1.tsum_add hds]
        exact Summable.tsum_le_tsum hle S0.u_sum (hone.1.add hds)
      have h2 := hone.2
      rw [hdt] at h1
      change ∑' m, tm ρ us m ≤ 2
      linarith [show 256 * ρ ^ 3 ≤ 1 by linarith [hρ3]]
    refine ⟨{ S0 with
      h := hs
      K := fun a b => K z a b
      κ := δ2
      LK := Lb
      U := 2
      Hh := 2
      Dh := 4
      V := 4 * ρ
      H := 16 * ρ
      u_nb := hu2
      h_nb := nb_hs hρ0.le hρ64
      du_nb := ⟨S0.b_sum, S0.b_small⟩
      dh_nb := nb_dhs hρ0.le hρ64
      dh_adm := adm_ddhs hρ0.le hρ64
      v_nb := nb_v hρ0.le hρ64
      one_nb := hone
      K_sup := hKle
      K_row := hKrow
      κ_nonneg := hδ20.le
      LK_nonneg := hLb0
      H_eq := by ring
      small_H := by linarith
      small := by
        change 256 * ρ ^ 3 * 2 + 256 * ρ ^ 3 + 2 * (16 * ρ) * δ2 ≤ 1 / 2
        rw [hwρ]
        linarith [hρ3]
      small' := by
        change 2 * Lb * (128 * ρ ^ 2 * 2 + 2 * (128 * ρ ^ 2 * 2 + 4 * 2) * δ2) ≤ ρ
        rw [hwρ]
        have h1 : 128 * ρ ^ 2 * 2 + 2 * (128 * ρ ^ 2 * 2 + 4 * 2) * (ρ ^ 2 / 3) ≤ 262 * ρ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hρsmall (sq_nonneg ρ)
          linear_combination (2 / 3 : ℝ) * this
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
        have h2 := mul_le_mul_of_nonneg_right hLρ' hρ0.le
        have h3 : 0 ≤ Lb * ρ ^ 2 := mul_nonneg hLb0 (sq_nonneg _)
        linear_combination h2 + 16 * h3 }, rfl, rfl, rfl, rfl, rfl, ?_⟩
    change 256 * ρ ^ 3 * 2 + 256 * ρ ^ 3 + 2 * (16 * ρ) * δ2 ≤ 800 * ρ ^ 3
    rw [hwρ]
    have : 0 ≤ ρ ^ 3 := pow_nonneg hρ0.le _
    linarith
  -- the functions of `z`
  set X : Finset (Fin N) → ℂ → ℂ := fun V z => Xf (Γ z) (fun a b => K z a b) V with hX
  have hXS : ∀ z (S : HSetup N), S.Γ = Γ z → S.K = (fun a b => K z a b) → S.u = us → S.h = hs →
      ∀ V, S.X V = X V z := by
    intro z S h1 h2 h3 h4 V
    simp only [HSetup.X, HSetup.F, HSetup.G, h1, h2, h3, h4, hX, Xf]
  have hXne : ∀ z : ℂ, ‖z‖ < R → ∀ V, X V z ≠ 0 := by
    intro z hz V
    obtain ⟨S, h1, h2, h3, h4, -, -⟩ := hS z hz
    rw [← hXS z S h1 h2 h3 h4]
    exact S.X_ne_zero V
  set ε : ℝ := 800 * ρ ^ 3 with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by rw [hε]; linarith [hρ3]
  have hXr : ∀ z : ℂ, ‖z‖ < R → ∀ V : Finset (Fin N), ∀ a ∈ V,
      ‖X V z - X (V.erase a) z‖ ≤ ε * ‖X (V.erase a) z‖ := by
    intro z hz V a ha
    obtain ⟨S, h1, h2, h3, h4, -, h5⟩ := hS z hz
    have h := S.X_ratio V a ha
    rw [hXS z S h1 h2 h3 h4, hXS z S h1 h2 h3 h4] at h
    exact h.trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
  -- holomorphy
  set U : Set ℂ := ball (0 : ℂ) R with hU
  have hUo : IsOpen U := isOpen_ball
  have hUz : ∀ z ∈ U, ‖z‖ < R := fun z hz => mem_ball_zero_iff.1 hz
  have hgd : ∀ a b, DifferentiableOn ℂ (fun z => gz A z a b) U := fun a b =>
    diff_gz_entry A (fun z hz => hzn A hAn z (hUz z hz)) (by linarith) a b
  have hΓd : ∀ a b, DifferentiableOn ℂ (fun z => Γ z a b) U := fun a b =>
    ((hgd a b).add (hgd b a)).div_const 2
  have hKd : ∀ a b, DifferentiableOn ℂ (fun z => K z a b) U := fun a b => by
    have h := (diff_gz_entry (-B) (fun z hz => hzn (-B) ((norm_neg B).le.trans hBn) z (hUz z hz))
      (show w ≤ 1 / 2 by linarith) a b).neg
    exact h
  have hXd : ∀ V, DifferentiableOn ℂ (X V) U := by
    intro V
    refine DifferentiableOn.fun_sum fun S' _ => DifferentiableOn.mul ?_ ?_
    · unfold dK
      simp only [det_apply']
      exact DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul
        (DifferentiableOn.fun_finsetProd fun i _ => hKd _ _)
    · refine DifferentiableOn.fun_sum fun R' _ => (differentiableOn_const _).mul ?_
      have h0 : (0 : ℂ) ∈ U := mem_ball_self hR0
      obtain ⟨S, h1, h2, h3, h4, hρS, -⟩ := hS 0 (hUz 0 h0)
      have hadm : ∀ a, Adm ρ (phiH us hs V R' 0 a) := by
        intro a
        unfold phiH
        split_ifs
        · exact (nb_hs hρ0.le hρ64).adm hρ0.le
        · have h := S.adm_u'
          rw [h3, hρS] at h
          exact h
        · exact OneFactorizations.ClusterExpansion.Adm_single _ _
      exact E_diff Γ hΓs (fun _ => phiH us hs V R' 0) hUo hΓd (fun a m => differentiableOn_const _) hδ20
        (fun z hz => hΓbd z (hUz z hz)) hρδ hρ0.le (phiH us hs V R' 0) hadm (fun _ _ _ _ => le_rfl)
  -- the determinant
  obtain ⟨l, hl⟩ := det_one_sub B hBh hBn (show R * β0 ≤ 1 / 2 by rw [hRβ]; linarith)
  have hρ16 : ρ ≤ 1 / 16 := by linarith
  obtain ⟨k, hkd, hk⟩ := det_log A hAt β0 hAn R w ρ hR0 hRβ.symm hw0 (by linarith) hρ hρ16
  -- the logarithm, one vertex at a time
  set V : ℕ → Finset (Fin N) := fun i => univ.filter fun a => a.val < i with hV
  set ℓ : ℕ → ℂ → ℂ := fun i z => Complex.log (X (V (i + 1)) z / X (V i) z) with hℓ
  have hratio : ∀ z : ℂ, ‖z‖ < R → ∀ i ∈ range N, ‖X (V (i + 1)) z / X (V i) z - 1‖ ≤ ε := by
    intro z hz i hi
    rw [mem_range] at hi
    have hmem : (⟨i, hi⟩ : Fin N) ∈ V (i + 1) := by simp [hV]
    have he : (V (i + 1)).erase ⟨i, hi⟩ = V i := by
      ext a
      simp only [hV, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff]
      omega
    have h := hXr z hz _ _ hmem
    rw [he] at h
    have h0 := hXne z hz (V i)
    rw [div_sub_one h0, norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
    exact h
  have hX0 : ∀ z : ℂ, X ∅ z = 1 := by
    intro z
    have h1 : E (Γ z) (phiH us hs ∅ ∅ 0) = 1 := by
      unfold E
      rw [tsum_eq_single 0]
      · simp [phiH, OneFactorizations.ClusterExpansion.haf_zero]
      · intro m hm
        obtain ⟨a, ha⟩ := Function.ne_iff.1 hm
        have : phiH us hs ∅ ∅ 0 a (m a) = 0 := by
          simp only [phiH, Finset.notMem_empty, if_false]
          exact Pi.single_eq_of_ne ha _
        rw [prod_eq_zero (mem_univ a) this, zero_mul]
    simp only [hX, Xf, powerset_empty, sum_singleton, dK_empty, h1, card_empty, pow_zero, one_mul]
  have hprod : ∀ z : ℂ, ‖z‖ < R → ∀ m, m ≤ N → Complex.exp (∑ i ∈ range m, ℓ i z) = X (V m) z := by
    intro z hz m
    induction m with
    | zero =>
      intro _
      have : V 0 = ∅ := by simp [hV]
      rw [sum_range_zero, Complex.exp_zero, this, hX0]
    | succ m ih =>
      intro hm
      rw [sum_range_succ, Complex.exp_add, ih (by omega), hℓ]
      dsimp only
      rw [Complex.exp_log (div_ne_zero (hXne z hz _) (hXne z hz _)), mul_div_cancel₀ _ (hXne z hz _)]
  refine ⟨fun z => l z + k z + ∑ i ∈ range N, ℓ i z, fun z hz => ?_⟩
  have hzR : ‖z‖ < R := by
    refine lt_of_le_of_lt hz ?_
    have : (0 : ℝ) < (j : ℝ) ^ (2 * etaZ) := by positivity
    rw [hR]; linarith
  have hzU : z ∈ U := mem_ball_zero_iff.2 hzR
  obtain ⟨hld, hle, hln⟩ := hl z hzR
  refine ⟨?_, ?_, ?_⟩
  · refine (hld.add (hkd z hzU)).add (DifferentiableAt.fun_sum fun i hi => ?_)
    have hd : ∀ V', DifferentiableAt ℂ (X V') z := fun V' => (hXd V').differentiableAt (hUo.mem_nhds hzU)
    refine ((hd _).div (hd _) (hXne z hzR _)).clog ?_
    have h := Complex.mem_slitPlane_of_norm_lt_one (z := X (V (i + 1)) z / X (V i) z - 1)
      (lt_of_le_of_lt (hratio z hzR i hi) (lt_of_le_of_lt hε2 (by norm_num)))
    rwa [add_sub_cancel] at h
  · have hVN : V N = univ := by
      ext a; simp [hV]
    have hzB := hzn B hBn z hzR
    have hzA := hzn A hAn z hzR
    have hΩ1 : ‖z • (-B)‖ ≤ w := by rwa [smul_neg, norm_neg]
    have hKeq : (1 - z • B) * (1 + K z) = 1 := by
      have h := gz_eq (-B) hΩ1 (show w ≤ 1 / 2 by linarith)
      rw [smul_neg, ← sub_eq_add_neg] at h
      rw [hK]
      dsimp only
      rw [← sub_eq_add_neg, mul_sub, mul_one, h]
      abel
    have hsolve : ∀ y v : Fin (N + N) → ℂ, (∀ c, y c = ∑ d, W2 (z • B) c d * (v d - y d)) →
        ∀ c, y c = ∑ d, Γ z c d * v d := by
      intro y v h c
      rw [hΓg z hzR]
      change y c = (gz A z *ᵥ v) c
      refine congrFun ?_ c
      have h1 : (1 + z • A) *ᵥ y = (z • A) *ᵥ v := by
        funext a
        rw [add_mulVec, one_mulVec, Pi.add_apply]
        have h2 : ((z • A) *ᵥ v) a - ((z • A) *ᵥ y) a = y a := by
          conv_rhs => rw [h a, hW2s]
          simp only [mulVec, dotProduct, mul_sub, sum_sub_distrib]
        linear_combination -h2
      have h3 : (1 + z • A) *ᵥ y = (1 + z • A) *ᵥ (gz A z *ᵥ v) := by
        rw [h1, mulVec_mulVec, gz_eq A hzA (by linarith)]
      obtain ⟨q, hq⟩ := unit_one_add A hzA (show w ≤ 1 / 2 by linarith)
      have h4 := congrArg (fun t => (↑q⁻¹ : Matrix (Fin (N + N)) (Fin (N + N)) ℂ) *ᵥ t) h3
      simp only [mulVec_mulVec, ← mul_assoc] at h4 ⊢
      rw [← hq] at h4
      simpa only [Units.inv_mul, one_mul, one_mulVec] using h4
    have hr := rep (Bm G p) (z • B) (K z) (Γ z) z (fun a b => rfl)
      (fun a b => by rw [Matrix.smul_apply, Matrix.smul_apply, hBs])
      (fun a => by rw [Matrix.smul_apply, hBd, smul_zero])
      (fun a => by
        simp only [Matrix.smul_apply, ← smul_sum]
        exact (congrArg (z • ·) (hBr a)).trans (smul_zero z)) hKeq (hΓs z) hδ20
      (bd_of_norm (W2 (z • B)) (by rw [hW2s]; exact hzA.trans (by linarith))) hρδ hρ0 hρ16 hsolve
    have hmom : mom (W2 (z • B)) gs 0 = Complex.exp (k z) := by
      have e : (W2 (z • B) : Fin (N + N) → Fin (N + N) → ℂ) = fun a b => z * A a b := by
        rw [hW2s]
        rfl
      rw [e]
      exact (hk z hzU).1
    rw [hr, hle, hmom, Complex.exp_add, Complex.exp_add, hprod z hzR N le_rfl, hVN]
  · have h1 : ∀ i ∈ range N, ‖ℓ i z‖ ≤ 3 / 2 * ε := by
      intro i hi
      have h := hratio z hzR i hi
      have h2 := Complex.norm_log_one_add_half_le_self (h.trans hε2)
      rw [add_sub_cancel] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left h (by norm_num))
    have h3 := (norm_sum_le (range N) fun i => ℓ i z).trans (sum_le_sum h1)
    rw [sum_const, card_range, nsmul_eq_mul] at h3
    have h4 : ‖l z‖ ≤ 3 / 2 * N * w := by rw [← hRβ]; exact hln
    have h5 : ‖k z‖ ≤ (N + N : ℕ) * w := (hk z hzU).2
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h4 h5)) h3).trans ?_)
    have h6 : 4 * w + 1200 * ρ ^ 3 ≤ δ := hfin
    have h7 := mul_le_mul_of_nonneg_left h6 hN0.le
    have h8 : 0 ≤ (N : ℝ) * w := mul_nonneg hN0.le hw0.le
    have h9 : N = 2 * n + 1 := rfl
    simp only [hε, h9] at h7 h8 ⊢
    push_cast at h7 h8 ⊢
    linear_combination h7 + h8 / 2

theorem zeroFree : ZeroFree := zeroFree_of_steps identityStep remainderStep clusterStep saddleStep

end

end HamiltonDecompositions
