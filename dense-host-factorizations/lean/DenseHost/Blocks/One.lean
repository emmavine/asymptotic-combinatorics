module

public import DenseHost.Steps
public import DenseHost.Hosts
public import DenseHost.Blocks.OneWeight
public import DenseHost.Blocks.OneBound
public import OneFactorizations.SaddlePoint.Main

@[expose] public section

/-!
# `StepOne`: the number of perfect matchings of the blow-up of the host
-/

namespace DenseHost.Blocks

open Finset Filter Matrix Metric Polynomial OneFactorizations OneFactorizations.Common
open OneFactorizations.ClusterExpansion
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

/-! ## Linear algebra -/

/-- The complex operator norm of a real matrix is at most its real operator norm. -/
lemma norm_map_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) {c : ℝ} (hc0 : 0 ≤ c) (h : opNorm M ≤ c) :
    ‖M.map Complex.ofReal‖ ≤ c := by
  have key0 := (opNorm_le_iff M hc0).1 h
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun x => ?_
  have key : ∑ u, ‖(M.map Complex.ofReal *ᵥ x.ofLp) u‖ ^ 2 ≤ c ^ 2 * ∑ u, ‖x.ofLp u‖ ^ 2 := by
    have h1 : ∀ u, ‖(M.map Complex.ofReal *ᵥ x.ofLp) u‖ ^ 2 =
        (∑ v, M u v * (x.ofLp v).re) ^ 2 + (∑ v, M u v * (x.ofLp v).im) ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      simp only [mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have h2 : ∀ u, ‖x.ofLp u‖ ^ 2 = (x.ofLp u).re ^ 2 + (x.ofLp u).im ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    simp only [h1, h2, sum_add_distrib, mul_add]
    exact add_le_add (key0 fun v => (x.ofLp v).re) (key0 fun v => (x.ofLp v).im)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) key)).trans_eq ?_
  · exact sum_congr rfl fun u _ => by rw [ofLp_toEuclideanCLM]
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0]

lemma vec_bound {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) {c : ℝ} (h : ‖M‖ ≤ c) (v : Fin N → ℂ) :
    ∑ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
  have h1 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
  simpa using h3

/-- Entries of `X` when `(1 + A) X = A` and `A` is small. -/
lemma resolvent_entry {N : ℕ} (A X : Matrix (Fin N) (Fin N) ℂ) (hA : ∀ a b, A a b = A b a)
    (hX : (1 + A) * X = A) (hn : ‖A‖ ≤ 1 / 2) {e s : ℝ} (hs : 0 ≤ s) (he : ∀ a b, ‖A a b‖ ≤ e)
    (hr : ∀ a, ∑ b, ‖A a b‖ ^ 2 ≤ s) (a b : Fin N) : ‖X a b‖ ≤ e + 2 * s := by
  have hXe : X = A - A * X := by
    rw [add_mul, one_mul] at hX
    exact eq_sub_of_add_eq hX
  have hcol : ∑ c, ‖X c b‖ ^ 2 ≤ 4 * s := by
    set x : Fin N → ℂ := fun c => X c b with hx
    have h1 : ∀ c, x c = A c b - (A *ᵥ x) c := by
      intro c
      have := congrFun (congrFun hXe c) b
      simpa only [Matrix.sub_apply, Matrix.mul_apply, mulVec, dotProduct, hx] using this
    have h2 := vec_bound A hn x
    have h3 : ∑ c, ‖x c‖ ^ 2 ≤ ∑ c, (2 * ‖A c b‖ ^ 2 + 2 * ‖(A *ᵥ x) c‖ ^ 2) := by
      refine sum_le_sum fun c _ => ?_
      have h4 : ‖x c‖ ≤ ‖A c b‖ + ‖(A *ᵥ x) c‖ := by
        conv_lhs => rw [h1 c]
        exact norm_sub_le _ _
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h4 2, sq_nonneg (‖A c b‖ - ‖(A *ᵥ x) c‖)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h3
    have h5 : ∑ c, ‖A c b‖ ^ 2 ≤ s := by
      simp only [fun c => hA c b]; exact hr b
    change ∑ c, ‖x c‖ ^ 2 ≤ 4 * s
    nlinarith
  have h1 : ‖(A * X) a b‖ ≤ 2 * s := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    have h2 := sum_mul_sq_le_sq_mul_sq univ (fun c => ‖A a c‖) (fun c => ‖X c b‖)
    have h3 : (∑ c, ‖A a c‖ * ‖X c b‖) ^ 2 ≤ (2 * s) ^ 2 := by
      refine h2.trans ?_
      refine (mul_le_mul (hr a) hcol (sum_nonneg fun _ _ => sq_nonneg _) hs).trans_eq (by ring)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h3
  have h2 : X a b = A a b - (A * X) a b := by
    conv_lhs => rw [hXe]
    rfl
  rw [h2]
  exact (norm_sub_le _ _).trans (add_le_add (he a b) h1)

lemma trace_conj {N : ℕ} (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (X : Matrix (Fin N) (Fin N) ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U X).trace = X.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

/-- `E exp(-|ξ|²/2)` for the covariance `z A`, in terms of the eigenvalues of `A`. -/
lemma mom_gs_eigen {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hsym : Aᵀ = A) (β0 : ℝ)
    (hB : ‖A‖ ≤ β0) (hβ : 0 < β0) (hβ1 : 9 * β0 ≤ 1 / 1536) (z : ℂ) (hz : ‖z‖ < 9) :
    ClusterExpansion.mom (fun a b => z * A a b) gs 0 =
      Complex.exp (-(∑ i, Complex.log (1 + z * (hA.eigenvalues i : ℂ))) / 2) := by
  set l : Fin N → ℂ := fun i => (hA.eigenvalues i : ℂ) with hl
  set φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) hA.eigenvectorUnitary with hφ
  have hsp : A = φ (diagonal l) := hA.spectral_theorem
  have hlb : ∀ i, ‖l i‖ ≤ β0 := by
    intro i
    have h1 := Matrix.l2_opNorm_mulVec A (hA.eigenvectorBasis i)
    have h2 : (WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp) : EuclideanSpace ℂ (Fin N)) =
        l i • hA.eigenvectorBasis i := by
      rw [hA.mulVec_eigenvectorBasis i]
      ext a
      simp [hl]
    change ‖(WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp) : EuclideanSpace ℂ (Fin N))‖ ≤ _ at h1
    rw [h2, norm_smul, hA.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one] at h1
    exact h1.trans hB
  have hsmall : ∀ y : ℂ, ‖y‖ < 9 → ∀ i, ‖y * l i‖ < 1 := by
    intro y hy i
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul hy.le (hlb i) (norm_nonneg _) (by norm_num)) (by linarith)
  set h : ℂ → ℂ := fun y => -(∑ i, Complex.log (1 + y * l i)) / 2 with hh
  have hρ : Real.sqrt (6 * (9 * β0)) ≤ 1 / 16 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  refine mom_gs_eq_exp A hsym β0 hB 9 (9 * β0) _ (by norm_num) rfl (by positivity) (by linarith)
    rfl hρ h (fun y hy => ?_) (by simp [hh]) z (mem_ball_zero_iff.2 hz)
  rw [mem_ball_zero_iff] at hy
  have h1 : ∀ i, 1 + y * l i ≠ 0 := fun i =>
    Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (hsmall y hy i))
  have hd : HasDerivAt h (-(∑ i, l i / (1 + y * l i)) / 2) y := by
    refine ((HasDerivAt.fun_sum fun i _ => ?_).fun_neg).div_const 2
    have h2 : HasDerivAt (fun w => 1 + w * l i) (l i) y := by
      simpa using ((hasDerivAt_id y).mul_const (l i)).const_add 1
    exact h2.clog (Complex.mem_slitPlane_of_norm_lt_one (hsmall y hy i))
  refine hd.congr_deriv ?_
  congr 2
  have hT : Ring.inverse (1 + y • A) * A = φ (diagonal fun i => l i / (1 + y * l i)) := by
    have e1 : (1 + y • A) = φ (diagonal fun i => 1 + y * l i) := by
      have : (diagonal fun i => 1 + y * l i) = 1 + y • diagonal l := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [this, map_add, map_one, map_smul, ← hsp]
    have e2 : (1 + y • A) * φ (diagonal fun i => l i / (1 + y * l i)) = A := by
      rw [e1, ← map_mul, diagonal_mul_diagonal]
      conv_rhs => rw [hsp]
      congr 2
      funext i
      rw [mul_div_cancel₀ _ (h1 i)]
    have hu : IsUnit (1 + y • A) := by
      rw [e1]
      refine IsUnit.map φ (isUnit_iff_exists_inv.2 ⟨diagonal fun i => (1 + y * l i)⁻¹, ?_⟩)
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rw [mul_inv_cancel₀ (h1 i)]
    conv_lhs => arg 2; rw [← e2]
    exact Ring.inverse_mul_cancel_left _ _ hu
  change _ = (Ring.inverse (1 + y • A) * A).trace
  rw [hT, trace_conj, trace_diagonal]

/-- Second order expansion of `-∑ log(1 + z λ)/2`. -/
lemma log_expand {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (β0 : ℝ) (hB : ‖A‖ ≤ β0)
    (z : ℂ) (hz : ‖z‖ * β0 ≤ 1 / 2) :
    ‖-(∑ i, Complex.log (1 + z * (hA.eigenvalues i : ℂ))) / 2 + z * A.trace / 2 - z ^ 2 * (A * A).trace / 4‖
      ≤ ‖z‖ ^ 3 * β0 * (∑ i, hA.eigenvalues i ^ 2) / 2 ∧
      (A * A).trace = ((∑ i, hA.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  set l : Fin N → ℂ := fun i => (hA.eigenvalues i : ℂ) with hl
  set φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) hA.eigenvectorUnitary with hφ
  have hsp : A = φ (diagonal l) := hA.spectral_theorem
  have hlb : ∀ i, ‖l i‖ ≤ β0 := by
    intro i
    have h1 := Matrix.l2_opNorm_mulVec A (hA.eigenvectorBasis i)
    have h2 : (WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp) : EuclideanSpace ℂ (Fin N)) =
        l i • hA.eigenvectorBasis i := by
      rw [hA.mulVec_eigenvectorBasis i]
      ext a
      simp [hl]
    change ‖(WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp) : EuclideanSpace ℂ (Fin N))‖ ≤ _ at h1
    rw [h2, norm_smul, hA.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one] at h1
    exact h1.trans hB
  have t1 : A.trace = ∑ i, l i := by
    conv_lhs => rw [hsp]
    rw [trace_conj, trace_diagonal]
  have t2 : (A * A).trace = ∑ i, l i ^ 2 := by
    conv_lhs => rw [hsp]
    rw [← map_mul, diagonal_mul_diagonal, trace_conj, trace_diagonal]
    exact sum_congr rfl fun i _ => (sq _).symm
  have t3 : (A * A).trace = ((∑ i, hA.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    rw [t2]; push_cast; rfl
  refine ⟨?_, t3⟩
  have e : -(∑ i, Complex.log (1 + z * l i)) / 2 + z * A.trace / 2 - z ^ 2 * (A * A).trace / 4 =
      -(∑ i, (Complex.log (1 + z * l i) - (z * l i - (z * l i) ^ 2 / 2))) / 2 := by
    rw [t1, t2]
    simp only [sum_sub_distrib, ← sum_div, mul_pow, ← mul_sum]
    ring
  rw [e, norm_div, norm_neg, Complex.norm_two]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) zero_le_two
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hu : ‖z * l i‖ ≤ 1 / 2 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hlb i) (norm_nonneg _)).trans hz
  have h1 := Complex.norm_log_sub_logTaylor_le 2 (z := z * l i) (by linarith)
  have h2 : Complex.logTaylor 3 (z * l i) = z * l i - (z * l i) ^ 2 / 2 := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  rw [h2] at h1
  have h3 : (1 - ‖z * l i‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have h4 : ‖l i‖ ^ 2 = hA.eigenvalues i ^ 2 := by
    rw [hl]; simp
  have h5 : ‖z * l i‖ ^ 3 ≤ ‖z‖ ^ 3 * β0 * hA.eigenvalues i ^ 2 := by
    rw [norm_mul, mul_pow, ← h4, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (hlb i) (sq_nonneg _)
  refine h1.trans (le_trans ?_ h5)
  rw [show (((2 : ℕ) : ℝ) + 1) = 3 by norm_num, show 2 + 1 = 3 from rfl, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (norm_nonneg _) 3)

/-! ## The weights -/

lemma us_beta {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : ‖us m‖ * beta r m ≤ (8 * r) ^ m := by
  rcases m with _ | m
  · simp [us, beta_zero]
  have h1 := us_le hr m
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (bs_bound' hr m) (mul_nonneg zero_le_two hr))
  have h3 : ‖us (m + 1)‖ * beta r (m + 1) ≤ ‖us (m + 1)‖ * beta r (m + 1) * 2 ^ (m + 1) :=
    le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (beta_nonneg hr _)) (one_le_pow₀ one_le_two)
  refine (h3.trans h2).trans ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by positivity) _)

lemma us_sum {r : ℝ} (hr : 0 ≤ r) (h8 : 8 * r ≤ 1 / 2) (M : ℕ) :
    ∑ m ∈ range M, ‖us m‖ * beta r m ≤ 1 + 2 * (8 * r) ^ 3 := by
  have x0 : 0 ≤ 8 * r := by positivity
  have h1 : us 1 = 0 := by simp [us, bs]
  have h2 : us 2 = 0 := by simp [us, bs]
  have key : ∑ m ∈ range (M + 3), ‖us m‖ * beta r m ≤ 1 + 2 * (8 * r) ^ 3 := by
    rw [add_comm M 3, sum_range_add]
    refine add_le_add (le_of_eq ?_) ?_
    · simp [sum_range_succ, h1, h2, us, bs, beta_zero]
    · refine (sum_le_sum fun m _ => (us_beta hr (3 + m)).trans_eq (pow_add _ _ _)).trans ?_
      rw [← mul_sum, mul_comm 2]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg x0 _)
      exact (sum_le_sum fun m _ => pow_le_pow_left₀ x0 h8 m).trans (sum_geometric_two_le M)
  refine le_trans ?_ key
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun m _ _ =>
    mul_nonneg (norm_nonneg _) (beta_nonneg hr _)

lemma beta_split (i l j : ℕ) (hj : 1 ≤ j) {r : ℝ} (hr : 0 ≤ r) :
    beta r (i + l) ≤ beta (r * Real.sqrt ((j + 1) / j)) i * beta (r * Real.sqrt (j + 1)) l := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  set x : ℝ := j / (j + 1) with hx
  set y : ℝ := 1 / (j + 1) with hy
  have x0 : 0 < x := by positivity
  have y0 : 0 < y := by positivity
  have h1 : ((i + l).choose i : ℝ) * (x ^ i * y ^ l) ≤ 1 := by
    have h2 : (x + y) ^ (i + l) = 1 := by
      rw [hx, hy, ← add_div, div_self (by positivity), one_pow]
    rw [add_pow] at h2
    have h3 := single_le_sum (f := fun m => x ^ m * y ^ (i + l - m) * ((i + l).choose m : ℝ))
      (fun m _ => by positivity) (mem_range.2 (show i < i + l + 1 by omega))
    rw [h2, Nat.add_sub_cancel_left] at h3
    linarith
  have h4 : ((i + l).choose i : ℝ) ≤ ((j + 1) / j : ℝ) ^ i * (j + 1 : ℝ) ^ l := by
    have e : ((j + 1) / j : ℝ) ^ i * (j + 1 : ℝ) ^ l = (x ^ i * y ^ l)⁻¹ := by
      rw [mul_inv, ← inv_pow, ← inv_pow, hx, hy, inv_div, one_div, inv_inv]
    rw [e, ← one_div, le_div_iff₀ (by positivity)]
    exact h1
  have h5 : ((i + l).factorial : ℝ) = (i + l).choose i * i.factorial * l.factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial l i
    rw [add_comm l i] at this
    exact_mod_cast (show (i + l).factorial = (i + l).choose i * i.factorial * l.factorial by
      rw [← this]; ring)
  have h7 : Real.sqrt (i + l).factorial ≤ Real.sqrt ((j + 1) / j) ^ i * Real.sqrt (j + 1) ^ l *
      (Real.sqrt i.factorial * Real.sqrt l.factorial) := by
    have e : ∀ (a : ℝ), 0 ≤ a → ∀ m : ℕ, Real.sqrt a ^ m = Real.sqrt (a ^ m) := fun a ha m => by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (pow_nonneg ha _) (pow_nonneg (Real.sqrt_nonneg _) _),
        ← mul_pow, Real.mul_self_sqrt ha]
    rw [e _ (by positivity), e _ (by positivity), ← Real.sqrt_mul (Nat.cast_nonneg _),
      ← Real.sqrt_mul (by positivity), h5]
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((j + 1) / j : ℝ) ^ i * (j + 1 : ℝ) ^ l)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  unfold beta
  refine (mul_le_mul_of_nonneg_right h7 (pow_nonneg hr _)).trans_eq ?_
  rw [mul_pow, mul_pow, pow_add]
  ring

lemma uk_sum (j : ℕ) (hj : 1 ≤ j) : ∀ r : ℝ, 0 ≤ r → 8 * (r * Real.sqrt j) ≤ 1 / 2 → ∀ M : ℕ,
    ∑ m ∈ range M, ‖uk j m‖ * beta r m ≤ (1 + 2 * (8 * (r * Real.sqrt j)) ^ 3) ^ j := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro r hr h8 M
    rw [Nat.cast_one, Real.sqrt_one, mul_one] at h8 ⊢
    have e : ∀ m, uk 1 m = us m := fun m => by rw [uk, pow_one, PowerSeries.coeff_mk]
    simp only [e, pow_one]
    exact us_sum hr h8 M
  | succ j hj ih =>
    intro r hr h8 M
    have j0 : (0 : ℝ) < j := by exact_mod_cast hj
    set r1 := r * Real.sqrt ((j + 1) / j) with hr1
    set r2 := r * Real.sqrt (j + 1) with hr2
    have r10 : 0 ≤ r1 := mul_nonneg hr (Real.sqrt_nonneg _)
    have r20 : 0 ≤ r2 := mul_nonneg hr (Real.sqrt_nonneg _)
    have e1 : r1 * Real.sqrt j = r2 := by
      rw [hr1, hr2, mul_assoc, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ j0.ne']
    push_cast at h8 ⊢
    rw [← hr2] at h8 ⊢
    have h9 : 8 * r2 ≤ 1 / 2 := h8
    have hA := ih r1 r10 (by rw [e1]; exact h9) M
    rw [e1] at hA
    have hB := us_sum r20 h9 M
    have e2 : ∀ m, uk (j + 1) m = ∑ x ∈ antidiagonal m, uk j x.1 * us x.2 := by
      intro m
      rw [uk, pow_succ, PowerSeries.coeff_mul]
      exact sum_congr rfl fun x _ => by rw [uk, PowerSeries.coeff_mk]
    set f : ℕ → ℝ := fun i => ‖uk j i‖ * beta r1 i with hf
    set g : ℕ → ℝ := fun l => ‖us l‖ * beta r2 l with hg
    have f0 : ∀ i, 0 ≤ f i := fun i => mul_nonneg (norm_nonneg _) (beta_nonneg r10 _)
    have g0 : ∀ l, 0 ≤ g l := fun l => mul_nonneg (norm_nonneg _) (beta_nonneg r20 _)
    have h1 : ∀ m ∈ range M, ‖uk (j + 1) m‖ * beta r m ≤ ∑ x ∈ antidiagonal m, f x.1 * g x.2 := by
      intro m _
      rw [e2]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (beta_nonneg hr _)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      rw [norm_mul, ← hx]
      refine (mul_le_mul_of_nonneg_left (beta_split x.1 x.2 j hj hr)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
      simp only [hf, hg, hr1, hr2]
      ring
    have h2 : ∑ m ∈ range M, ∑ x ∈ antidiagonal m, f x.1 * g x.2 ≤
        (∑ i ∈ range M, f i) * ∑ l ∈ range M, g l := by
      rw [sum_mul_sum, ← sum_product']
      rw [sum_sigma']
      refine sum_le_sum_of_injOn (fun y => y.2) (fun a ha b hb hab => ?_) (fun y hy => ?_)
        (fun y _ => le_rfl) (fun y _ _ => mul_nonneg (f0 _) (g0 _))
      · rw [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_coe, HasAntidiagonal.mem_antidiagonal] at ha hb
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        dsimp only at hab
        subst hab
        obtain rfl : a1 = b1 := by
          have k1 := ha.2
          have k2 := hb.2
          dsimp only at k1 k2
          omega
        rfl
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        rw [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
        exact mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩
    refine (sum_le_sum h1).trans (h2.trans ?_)
    rw [pow_succ]
    exact mul_le_mul hA hB (sum_nonneg fun l _ => g0 l) (pow_nonneg (by positivity) _)

/-- The tail of `u_k`. -/
lemma uk_tail {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) (h8 : 8 * (r * Real.sqrt k) ≤ 1 / 2)
    (hsm : 2 * k * (8 * (r * Real.sqrt k)) ^ 3 ≤ 1) (M : ℕ) :
    ∑ m ∈ Ico 1 M, ‖uk k m‖ * beta r m ≤ 4 * k * (8 * (r * Real.sqrt k)) ^ 3 := by
  set x := 8 * (r * Real.sqrt k) with hx
  have x0 : 0 ≤ x := mul_nonneg (by norm_num) (mul_nonneg hr (Real.sqrt_nonneg _))
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; rw [Ico_eq_empty (by omega), sum_empty]; positivity
  have h1 := uk_sum k hk r hr h8 M
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hM] at h1
  have u0 : uk k 0 = 1 := by
    rw [uk, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, us, one_pow]
  rw [u0, norm_one, beta_zero, one_mul, zero_add] at h1
  have h2 : (1 + 2 * x ^ 3) ^ k ≤ Real.exp (2 * k * x ^ 3) := by
    have h3 : 1 + 2 * x ^ 3 ≤ Real.exp (2 * x ^ 3) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) h3 k).trans_eq ?_
    rw [← Real.exp_nat_mul]; ring_nf
  have h4 : Real.exp (2 * k * x ^ 3) - 1 ≤ 2 * (2 * k * x ^ 3) := by
    have h5 := Real.abs_exp_sub_one_le (x := 2 * k * x ^ 3) (by rw [abs_of_nonneg (by positivity)]; exact hsm)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * k * x ^ 3 by positivity)] at h5
    exact (le_abs_self _).trans h5
  linarith

end

end DenseHost.Blocks
