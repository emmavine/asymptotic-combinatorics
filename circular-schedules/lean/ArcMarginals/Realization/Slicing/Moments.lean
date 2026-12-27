module

public import Mathlib
public import ArcMarginals.Common.FiniteProbability
public import ArcMarginals.Common.Hypercube

@[expose] public section

/-!
# Matrix moments and sampling of positive forms
-/

set_option linter.unusedSectionVars false

namespace Realization.Slicing

open Finset Matrix

variable {m : Type} [Fintype m] [DecidableEq m]

/-! ## Spectral decomposition of a real symmetric matrix -/

/-- `U diag(f) Uᵀ` in the eigenbasis of `A`. -/
noncomputable def specFun {A : Matrix m m ℝ} (hA : A.IsHermitian) (f : m → ℝ) : Matrix m m ℝ :=
  (hA.eigenvectorUnitary : Matrix m m ℝ) * diagonal f * star (hA.eigenvectorUnitary : Matrix m m ℝ)

section Spec

variable {A B : Matrix m m ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)

lemma star_mul_U : star (hA.eigenvectorUnitary : Matrix m m ℝ) * hA.eigenvectorUnitary = 1 :=
  Unitary.coe_star_mul_self _

lemma U_mul_star : (hA.eigenvectorUnitary : Matrix m m ℝ) * star (hA.eigenvectorUnitary : Matrix m m ℝ) = 1 :=
  Unitary.coe_mul_star_self _

lemma specFun_eigen : specFun hA hA.eigenvalues = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma specFun_one : specFun hA (fun _ => 1) = 1 := by
  unfold specFun
  rw [diagonal_one, Matrix.mul_one, U_mul_star]

lemma specFun_mul (f g : m → ℝ) : specFun hA f * specFun hA g = specFun hA (fun i => f i * g i) := by
  unfold specFun
  rw [← diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (hA.eigenvectorUnitary : Matrix m m ℝ)), star_mul_U, Matrix.one_mul]

lemma specFun_sub (f g : m → ℝ) : specFun hA f - specFun hA g = specFun hA (fun i => f i - g i) := by
  unfold specFun
  rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma specFun_pow (k : ℕ) : A ^ k = specFun hA (fun i => hA.eigenvalues i ^ k) := by
  induction k with
  | zero => simp [specFun_one]
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => arg 2; rw [← specFun_eigen hA]
    rw [specFun_mul]
    congr 1

lemma specFun_psd {f : m → ℝ} (hf : ∀ i, 0 ≤ f i) : (specFun hA f).PosSemidef := by
  unfold specFun
  rw [star_eq_conjTranspose]
  exact (PosSemidef.diagonal hf).mul_mul_conjTranspose_same _

/-- The squared scalar products of the two eigenbases. -/
noncomputable def overlap (i j : m) : ℝ :=
  ((star (hA.eigenvectorUnitary : Matrix m m ℝ) * hB.eigenvectorUnitary) i j) ^ 2

lemma trace_specFun_mul (f g : m → ℝ) :
    trace (specFun hA f * specFun hB g) = ∑ i, ∑ j, f i * g j * overlap hA hB i j := by
  unfold specFun overlap
  set U := (hA.eigenvectorUnitary : Matrix m m ℝ)
  set W := (hB.eigenvectorUnitary : Matrix m m ℝ)
  set M := star U * W with hM
  have h1 : trace (U * diagonal f * star U * (W * diagonal g * star W)) =
      trace (diagonal f * M * diagonal g * star M) := by
    have : star M = star W * U := by rw [hM, star_mul, star_star]
    rw [this, hM]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [h1]
  unfold trace
  refine sum_congr rfl fun i _ => ?_
  change ∑ j, (diagonal f * M * diagonal g) i j * (star M) j i = _
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, diagonal_mul, star_apply, star_trivial]
  ring

lemma trace_specFun (f : m → ℝ) : trace (specFun hA f) = ∑ i, f i := by
  unfold specFun
  rw [trace_mul_cycle, star_mul_U, Matrix.one_mul, trace_diagonal]

end Spec

lemma trace_mul_nonneg {P Q : Matrix m m ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ trace (P * Q) := by
  rw [← specFun_eigen hP.1, ← specFun_eigen hQ.1, trace_specFun_mul]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hP.eigenvalues_nonneg i) (hQ.eigenvalues_nonneg j)) (sq_nonneg _)

lemma psd_pow {A : Matrix m m ℝ} (hA : A.PosSemidef) (k : ℕ) : (A ^ k).PosSemidef := by
  rw [specFun_pow hA.1]
  exact specFun_psd _ fun i => pow_nonneg (hA.eigenvalues_nonneg i) k

/-! ## The trace inequality -/

lemma scalar_trace_ineq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (x - y) * (x ^ (n + 1) - y ^ (n + 1)) ≤ (n + 1) * ((x - y) ^ 2 * (x ^ n + y ^ n)) := by
  have h : ∑ i ∈ range (n + 1), x ^ i * y ^ (n + 1 - 1 - i) ≤ (n + 1) * (x ^ n + y ^ n) := by
    have : ∀ i ∈ range (n + 1), x ^ i * y ^ (n + 1 - 1 - i) ≤ x ^ n + y ^ n := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [Nat.add_sub_cancel]
      rcases le_total x y with hxy | hxy
      · calc x ^ i * y ^ (n - i) ≤ y ^ i * y ^ (n - i) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy i) (pow_nonneg hy _)
          _ = y ^ n := by rw [← pow_add, Nat.add_sub_cancel' hin]
          _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hx _)
      · calc x ^ i * y ^ (n - i) ≤ x ^ i * x ^ (n - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) (pow_nonneg hx _)
          _ = x ^ n := by rw [← pow_add, Nat.add_sub_cancel' hin]
          _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hy _)
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  have e : x ^ (n + 1) - y ^ (n + 1) = (∑ i ∈ range (n + 1), x ^ i * y ^ (n + 1 - 1 - i)) * (x - y) :=
    (geom_sum₂_mul x y (n + 1)).symm
  rw [e]
  calc (x - y) * ((∑ i ∈ range (n + 1), x ^ i * y ^ (n + 1 - 1 - i)) * (x - y))
      = (x - y) ^ 2 * ∑ i ∈ range (n + 1), x ^ i * y ^ (n + 1 - 1 - i) := by ring
    _ ≤ (x - y) ^ 2 * ((n + 1) * (x ^ n + y ^ n)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

lemma trace_ineq {A B : Matrix m m ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (n : ℕ) :
    trace ((A - B) * (A ^ (n + 1) - B ^ (n + 1))) ≤
      (n + 1) * trace ((A - B) * (A - B) * (A ^ n + B ^ n)) := by
  set a := hA.1.eigenvalues
  set b := hB.1.eigenvalues
  set w := overlap hA.1 hB.1
  -- every mixed trace is a double sum
  have key : ∀ k l : ℕ, trace (A ^ k * B ^ l) = ∑ i, ∑ j, a i ^ k * b j ^ l * w i j := fun k l => by
    rw [specFun_pow hA.1 k, specFun_pow hB.1 l, trace_specFun_mul]
  have keyA : ∀ k : ℕ, trace (A ^ k) = ∑ i, ∑ j, a i ^ k * w i j := fun k => by
    have := key k 0
    simpa using this
  have keyB : ∀ k : ℕ, trace (B ^ k) = ∑ i, ∑ j, b j ^ k * w i j := fun k => by
    have := key 0 k
    simpa using this
  have eL : trace ((A - B) * (A ^ (n + 1) - B ^ (n + 1))) =
      trace (A ^ (n + 2)) - trace (A ^ 1 * B ^ (n + 1)) - trace (A ^ (n + 1) * B ^ 1)
        + trace (B ^ (n + 2)) := by
    have e1 : (A - B) * (A ^ (n + 1) - B ^ (n + 1)) =
        A ^ (n + 2) - A ^ 1 * B ^ (n + 1) - B * A ^ (n + 1) + B ^ (n + 2) := by
      rw [pow_succ' A (n + 1), pow_succ' B (n + 1), pow_one]
      noncomm_ring
    rw [e1, trace_add, trace_sub, trace_sub, trace_mul_comm B, pow_one B]
  have eR : ∀ (X Y : Matrix m m ℝ), trace ((X - Y) * (X - Y) * X ^ n) =
      trace (X ^ (n + 2)) - 2 * trace (X ^ (n + 1) * Y) + trace (X ^ n * (Y * Y)) := by
    intro X Y
    have e1 : (X - Y) * (X - Y) * X ^ n =
        X ^ (n + 2) - X * Y * X ^ n - Y * X ^ (n + 1) + Y * Y * X ^ n := by
      rw [show n + 2 = 2 + n by ring, pow_add X 2 n, pow_succ' X n, sq]
      noncomm_ring
    rw [e1, trace_add, trace_sub, trace_sub, trace_mul_comm Y (X ^ (n + 1)),
      trace_mul_comm (Y * Y)]
    have : trace (X * Y * X ^ n) = trace (X ^ (n + 1) * Y) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ]
    rw [this]; ring
  have eR2 : trace ((A - B) * (A - B) * (A ^ n + B ^ n)) =
      (trace (A ^ (n + 2)) - 2 * trace (A ^ (n + 1) * B ^ 1) + trace (A ^ n * B ^ 2)) +
      (trace (B ^ (n + 2)) - 2 * trace (A ^ 1 * B ^ (n + 1)) + trace (A ^ 2 * B ^ n)) := by
    have hsw : (A - B) * (A - B) = (B - A) * (B - A) := by noncomm_ring
    rw [Matrix.mul_add, trace_add, eR A B, hsw, eR B A, trace_mul_comm (B ^ (n + 1)),
      trace_mul_comm (B ^ n), pow_one, pow_one, sq, sq]
  rw [eL, eR2]
  simp only [key, keyA, keyB]
  have h := sum_le_sum (s := univ) fun i (_ : i ∈ univ) => sum_le_sum (s := univ) fun j (_ : j ∈ univ) =>
    mul_le_mul_of_nonneg_right (scalar_trace_ineq (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j) n)
      (show 0 ≤ w i j from sq_nonneg _)
  convert h using 1
  · simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      change _ = (a i - b j) * (a i ^ (n + 1) - b j ^ (n + 1)) * w i j
      ring
  · simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      change _ = (n + 1) * ((a i - b j) ^ 2 * (a i ^ n + b j ^ n)) * w i j
      ring

/-! ## Matrix moments -/

lemma trace_mono_right {P Q R : Matrix m m ℝ} (hP : (Q - P).PosSemidef) (hR : R.PosSemidef) :
    trace (P * R) ≤ trace (Q * R) := by
  have := trace_mul_nonneg hP hR
  rw [Matrix.sub_mul, trace_sub] at this
  linarith

theorem matrix_moment {H : Type} [Fintype H] (μ : H → ℝ) (hμ : ∀ h, 0 ≤ μ h) (hμ1 : ∑ h, μ h = 1)
    (K : H → H → ℝ) (hK : ∀ h h', 0 ≤ K h h') (hrev : ∀ h h', μ h * K h h' = μ h' * K h' h)
    (X : H → Matrix m m ℝ) (hX : ∀ h, (X h).PosSemidef) {c b δ : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ)
    (hΔ : ∀ h, ((∑ h', K h h' • (X h - X h')) - (c • X h - b • 1)).PosSemidef)
    (hV : ∀ h, (δ • (X h + 1) - ∑ h', K h h' • ((X h - X h') * (X h - X h'))).PosSemidef)
    (q : ℕ) (hq : 2 ≤ q) :
    ∑ h, μ h * trace (X h ^ q) ≤ Fintype.card m * (max 1 ((b + 2 * q * δ) / c)) ^ q := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  set M : ℕ → ℝ := fun k => ∑ h, μ h * trace (X h ^ k) with hM
  have hM0 : ∀ k, 0 ≤ M k := fun k => sum_nonneg fun h _ => mul_nonneg (hμ h) (by
    have := trace_mul_nonneg (psd_pow (hX h) k) PosSemidef.one
    simpa using this)
  set u := max 1 ((b + 2 * ((n + 2 : ℕ) : ℝ) * δ) / c) with hu
  have hu1 : (1 : ℝ) ≤ u := le_max_left _ _
  change M (n + 2) ≤ _
  -- the left side
  have h1 : c * M (n + 2) - b * M (n + 1) ≤
      ∑ h, ∑ h', μ h * K h h' * trace ((X h - X h') * X h ^ (n + 1)) := by
    simp only [hM, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun h _ => ?_
    have := trace_mono_right (hΔ h) (psd_pow (hX h) (n + 1))
    rw [Matrix.sub_mul, trace_sub, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul,
      Matrix.one_mul, ← pow_succ', Matrix.sum_mul, trace_sum] at this
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul] at this
    have := mul_le_mul_of_nonneg_left this (hμ h)
    simp only [mul_sum, mul_sub] at this
    calc c * (μ h * trace (X h ^ (n + 2))) - b * (μ h * trace (X h ^ (n + 1)))
        = μ h * (c * trace (X h ^ (n + 2))) - μ h * (b * trace (X h ^ (n + 1))) := by ring
      _ ≤ _ := this
      _ = _ := sum_congr rfl fun h' _ => by ring
  -- reversibility
  have swap : ∀ F : H → H → ℝ, ∑ h, ∑ h', μ h * K h h' * F h h' = ∑ h, ∑ h', μ h * K h h' * F h' h := by
    intro F
    rw [sum_comm]
    exact sum_congr rfl fun h _ => sum_congr rfl fun h' _ => by rw [hrev]
  have h2 : ∑ h, ∑ h', μ h * K h h' * trace ((X h - X h') * X h ^ (n + 1)) ≤
      (n + 1) * ∑ h, ∑ h', μ h * K h h' * trace ((X h - X h') * (X h - X h') * X h ^ n) := by
    set L := ∑ h, ∑ h', μ h * K h h' * trace ((X h - X h') * X h ^ (n + 1)) with hL
    set R := ∑ h, ∑ h', μ h * K h h' * trace ((X h - X h') * (X h - X h') * X h ^ n) with hR
    have hL2 : L + L = ∑ h, ∑ h', μ h * K h h' *
        trace ((X h - X h') * (X h ^ (n + 1) - X h' ^ (n + 1))) := by
      conv_lhs => arg 2; rw [hL, swap]
      rw [hL]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
      rw [← mul_add, ← trace_add]
      congr 2
      noncomm_ring
    have hR2 : R + R = ∑ h, ∑ h', μ h * K h h' *
        trace ((X h - X h') * (X h - X h') * (X h ^ n + X h' ^ n)) := by
      conv_lhs => arg 2; rw [hR, swap]
      rw [hR]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
      have hsw : (X h' - X h) * (X h' - X h) = (X h - X h') * (X h - X h') := by noncomm_ring
      rw [← mul_add, ← trace_add, hsw, ← Matrix.mul_add]
    have : L + L ≤ (n + 1) * (R + R) := by
      rw [hL2, hR2, mul_sum]
      refine sum_le_sum fun h _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun h' _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (trace_ineq (hX h) (hX h') n) (mul_nonneg (hμ h) (hK h h'))
    linarith
  have h3 : ∑ h, ∑ h', μ h * K h h' * trace ((X h - X h') * (X h - X h') * X h ^ n) ≤
      δ * (M (n + 1) + M n) := by
    rw [mul_add]
    simp only [hM, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun h _ => ?_
    have := trace_mono_right (hV h) (psd_pow (hX h) n)
    rw [Matrix.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, Matrix.add_mul, Matrix.one_mul,
      trace_add, ← pow_succ'] at this
    simp only [Matrix.smul_mul _ _ (X h ^ n), trace_smul, smul_eq_mul] at this
    have := mul_le_mul_of_nonneg_left this (hμ h)
    rw [mul_sum] at this
    calc ∑ h', μ h * K h h' * trace ((X h - X h') * (X h - X h') * X h ^ n)
        = ∑ h', μ h * (K h h' * trace ((X h - X h') * (X h - X h') * X h ^ n)) :=
          sum_congr rfl fun h' _ => by ring
      _ ≤ _ := this
      _ = _ := by ring
  have main : c * M (n + 2) ≤ b * M (n + 1) + (n + 1) * (δ * (M (n + 1) + M n)) := by
    have := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    linarith [h1]
  -- comparison of the moments
  rcases isEmpty_or_nonempty m with hm | hm
  · have : M (n + 2) = 0 := by simp [hM, trace]
    rw [this]; positivity
  set d : ℝ := ((Fintype.card m : ℕ) : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  by_contra hcon
  rw [not_le] at hcon
  set t : ℝ := (M (n + 2) / d) ^ (((n + 2 : ℕ) : ℝ)⁻¹) with ht
  have htq : t ^ (n + 2) = M (n + 2) / d :=
    Real.rpow_inv_natCast_pow (div_nonneg (hM0 _) hd0.le) (by omega)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (div_nonneg (hM0 _) hd0.le) _
  have hut : u < t := by
    refine lt_of_pow_lt_pow_left₀ (n + 2) ht0 ?_
    rw [htq, lt_div_iff₀ hd0, mul_comm]
    exact hcon
  have ht1 : 0 < t := lt_of_lt_of_le one_pos (hu1.trans hut.le)
  have hMk : ∀ k ≤ n + 2, M k ≤ d * t ^ k := by
    intro k hk
    set w : ℝ := (k : ℝ) / ((n + 2 : ℕ) : ℝ) with hw
    have hw0 : 0 ≤ w := by positivity
    have hw1 : w ≤ 1 := by
      rw [hw, div_le_one (by positivity)]; exact_mod_cast hk
    have young : ∀ x : ℝ, 0 ≤ x → x ^ k ≤ w * (t ^ k / t ^ (n + 2)) * x ^ (n + 2) + (1 - w) * t ^ k := by
      intro x hx
      have hy : 0 ≤ x / t := div_nonneg hx ht0
      have h := Real.geom_mean_le_arith_mean2_weighted hw0 (sub_nonneg.2 hw1)
        (pow_nonneg hy (n + 2)) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hy,
        show ((n + 2 : ℕ) : ℝ) * w = k by rw [hw]; field_simp] at h
      simp only [Real.rpow_natCast] at h
      rw [div_pow, div_pow, div_le_iff₀ (pow_pos ht1 _)] at h
      refine h.trans (le_of_eq ?_)
      ring
    have htr : ∀ h, trace (X h ^ k) ≤
        w * (t ^ k / t ^ (n + 2)) * trace (X h ^ (n + 2)) + d * ((1 - w) * t ^ k) := by
      intro h
      rw [specFun_pow (hX h).1 k, specFun_pow (hX h).1 (n + 2), trace_specFun, trace_specFun, hd,
        ← card_univ, ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => young _ ((hX h).eigenvalues_nonneg i)
    calc M k ≤ ∑ h, μ h * (w * (t ^ k / t ^ (n + 2)) * trace (X h ^ (n + 2)) + d * ((1 - w) * t ^ k)) :=
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (htr h) (hμ h)
      _ = w * (t ^ k / t ^ (n + 2)) * M (n + 2) + d * ((1 - w) * t ^ k) := by
          simp only [mul_add, sum_add_distrib, hM, mul_sum, ← sum_mul, hμ1, one_mul]
          congr 1
          exact sum_congr rfl fun h _ => by ring
      _ = d * t ^ k := by
          have : M (n + 2) = d * t ^ (n + 2) := by rw [htq]; field_simp
          rw [this]
          have h0 : t ^ (n + 2) ≠ 0 := (pow_pos ht1 _).ne'
          field_simp
          ring
  have e2 : M (n + 2) = d * t ^ (n + 2) := by rw [htq]; field_simp
  have hbound : c * (d * t ^ (n + 2)) ≤ (b + 2 * ((n + 2 : ℕ) : ℝ) * δ) * (d * t ^ (n + 1)) := by
    rw [← e2]
    have a1 := hMk (n + 1) (by omega)
    have a2 : M n ≤ d * t ^ (n + 1) := (hMk n (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hu1.trans hut.le) (by omega)) hd0.le)
    set T := d * t ^ (n + 1)
    have hT : 0 ≤ T := by positivity
    have a3 : (n + 1 : ℝ) * (δ * (M (n + 1) + M n)) ≤ (n + 1) * (δ * (T + T)) := by
      gcongr
    have a4 := mul_le_mul_of_nonneg_left a1 hb
    have a5 : 0 ≤ δ * T := mul_nonneg hδ hT
    have e3 : ((n + 2 : ℕ) : ℝ) = n + 2 := by push_cast; ring
    rw [e3]
    nlinarith
  have : c * t ≤ b + 2 * ((n + 2 : ℕ) : ℝ) * δ := by
    have h0 : 0 < d * t ^ (n + 1) := mul_pos hd0 (pow_pos ht1 _)
    refine le_of_mul_le_mul_right ?_ h0
    calc c * t * (d * t ^ (n + 1)) = c * (d * t ^ (n + 2)) := by ring
      _ ≤ _ := hbound
  have : t ≤ u := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hc, mul_comm]; exact this
  exact absurd hut (not_lt.2 this)

end Realization.Slicing
