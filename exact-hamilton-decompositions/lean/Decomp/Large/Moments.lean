module

public import Mathlib
public import ArcMarginals.Common.FiniteProbability

@[expose] public section

/-!
# Traces of powers of symmetric matrices

* `trace_mix`: `tr (D Z ^ r D Z' ^ s) ≤ tr (D² Z ^ (2p)) + tr (D² Z' ^ (2p))` for symmetric `D, Z, Z'` and `r + s = 2 p`.
* `moment_step`: for a sum `S` of independent centred symmetric matrices, `E tr S ^ (2p+2) ≤ (2p+1) v E tr S ^ (2p)`.
-/

namespace Decomp.Large

open Finset Matrix ArcMarginals

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The quadratic form of a matrix. -/
def qf (A : Matrix n n ℝ) (f : n → ℝ) : ℝ := f ⬝ᵥ (A *ᵥ f)

/-- Diagonalization of a symmetric matrix, with an orthogonal matrix. -/
lemma exists_diag {Z : Matrix n n ℝ} (hZ : Zᵀ = Z) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ ∀ r : ℕ, Z ^ r = U * diagonal (fun i => d i ^ r) * Uᵀ := by
  have hH : Z.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hZ]
  set U : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ) with hU
  have h1 : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff' (A := U)).1 hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have h2 : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff (A := U)).1 hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨U, hH.eigenvalues, h1, h2, fun r => ?_⟩
  have h3 : Z = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  induction r with
  | zero => simp [h2]
  | succ r ih =>
    rw [pow_succ, ih]
    refine (congrArg (fun M => U * diagonal (fun i => hH.eigenvalues i ^ r) * Uᵀ * M) h3).trans ?_
    calc U * diagonal (fun i => hH.eigenvalues i ^ r) * Uᵀ * (U * diagonal hH.eigenvalues * Uᵀ)
        = U * diagonal (fun i => hH.eigenvalues i ^ r) * (Uᵀ * U) * diagonal hH.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]; simp only [pow_succ]

lemma mix_bound (x y : ℝ) {r s p : ℕ} (h : r + s = 2 * p) : x ^ r * y ^ s ≤ x ^ (2 * p) + y ^ (2 * p) := by
  have e : ∀ z : ℝ, z ^ (2 * p) = |z| ^ (2 * p) := fun z => by rw [pow_mul, pow_mul, sq_abs]
  have h0 : x ^ r * y ^ s ≤ |x| ^ r * |y| ^ s := by rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
  refine h0.trans ?_
  rw [e x, e y, ← h]
  rcases le_total |x| |y| with c | c
  · calc |x| ^ r * |y| ^ s ≤ |y| ^ r * |y| ^ s := by gcongr
      _ = |y| ^ (r + s) := (pow_add _ _ _).symm
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · calc |x| ^ r * |y| ^ s ≤ |x| ^ r * |x| ^ s := by gcongr
      _ = |x| ^ (r + s) := (pow_add _ _ _).symm
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

lemma trace_diag (d e : n → ℝ) (B : Matrix n n ℝ) : trace (diagonal d * B * diagonal e * Bᵀ) = ∑ i, ∑ j, d i * e j * B i j ^ 2 := by
  simp only [trace, Matrix.diag_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [mul_diagonal, diagonal_mul, transpose_apply]; ring

/-- **The mixed trace.** -/
lemma trace_mix {D Z Z' : Matrix n n ℝ} (hD : Dᵀ = D) (hZ : Zᵀ = Z) (hZ' : Z'ᵀ = Z') {r s p : ℕ} (h : r + s = 2 * p) :
    trace (D * Z ^ r * D * Z' ^ s) ≤ trace (D * D * Z ^ (2 * p)) + trace (D * D * Z' ^ (2 * p)) := by
  obtain ⟨U, d, u1, u2, hU⟩ := exists_diag hZ
  obtain ⟨V, e, v1, v2, hV⟩ := exists_diag hZ'
  set B := Uᵀ * D * V with hB
  have hBt : Bᵀ = Vᵀ * D * U := by rw [hB, transpose_mul, transpose_mul, transpose_transpose, hD, Matrix.mul_assoc]
  have key : ∀ a b : ℕ, trace (D * Z ^ a * D * Z' ^ b) = ∑ i, ∑ j, d i ^ a * e j ^ b * B i j ^ 2 := by
    intro a b
    rw [← trace_diag, hU, hV, hBt, hB]
    rw [show D * (U * diagonal (fun i => d i ^ a) * Uᵀ) * D * (V * diagonal (fun i => e i ^ b) * Vᵀ) =
      (D * U) * (diagonal (fun i => d i ^ a) * Uᵀ * D * V * diagonal (fun i => e i ^ b) * Vᵀ) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have k1 : trace (D * D * Z ^ (2 * p)) = ∑ i, ∑ j, d i ^ (2 * p) * B i j ^ 2 := by
    have := key (2 * p) 0
    simp only [pow_zero, Matrix.mul_one, mul_one] at this
    rw [← this, trace_mul_comm (D * Z ^ (2 * p)) D, Matrix.mul_assoc]
  have k2 : trace (D * D * Z' ^ (2 * p)) = ∑ i, ∑ j, e j ^ (2 * p) * B i j ^ 2 := by
    have := key 0 (2 * p)
    simpa using this
  rw [key, k1, k2, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (mix_bound _ _ h) (sq_nonneg _)

/-- Comparison of traces against an even power. -/
lemma trace_mono {M M' Z : Matrix n n ℝ} (hZ : Zᵀ = Z) (h : ∀ f, qf M f ≤ qf M' f) (p : ℕ) :
    trace (M * Z ^ (2 * p)) ≤ trace (M' * Z ^ (2 * p)) := by
  have hp : (Z ^ p)ᵀ = Z ^ p := by rw [transpose_pow, hZ]
  have key : ∀ M : Matrix n n ℝ, trace (M * Z ^ (2 * p)) = ∑ j, qf M fun i => (Z ^ p) i j := by
    intro M
    rw [two_mul, pow_add, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [trace, Matrix.diag_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    have h1 : (Z ^ p) j i = (Z ^ p) i j := by conv_lhs => rw [← hp, transpose_apply]
    rw [h1]; rfl
  rw [key, key]
  exact sum_le_sum fun j _ => h _

lemma trace_even_nonneg {Z : Matrix n n ℝ} (hZ : Zᵀ = Z) (p : ℕ) : 0 ≤ trace (Z ^ (2 * p)) := by
  obtain ⟨U, d, u1, u2, hU⟩ := exists_diag hZ
  rw [hU, trace_mul_comm, ← Matrix.mul_assoc, u1, Matrix.one_mul, trace_diagonal]
  exact sum_nonneg fun i _ => by rw [pow_mul]; positivity

/-- The quadratic form is bounded by the traces of the even powers. -/
lemma qf_le_of_trace {Z : Matrix n n ℝ} (hZ : Zᵀ = Z) {p : ℕ} (hp : p ≠ 0) {μ : ℝ} (hμ : 0 ≤ μ) (h : trace (Z ^ (2 * p)) ≤ μ ^ (2 * p)) (f : n → ℝ) :
    |qf Z f| ≤ μ * ∑ i, f i ^ 2 := by
  obtain ⟨U, d, u1, u2, hU⟩ := exists_diag hZ
  have h1 : ∀ i, |d i| ≤ μ := by
    intro i
    rw [hU, trace_mul_comm, ← Matrix.mul_assoc, u1, Matrix.one_mul, trace_diagonal] at h
    have h2 : d i ^ (2 * p) ≤ μ ^ (2 * p) :=
      (single_le_sum (f := fun i => d i ^ (2 * p)) (fun i _ => by rw [pow_mul]; positivity) (mem_univ i)).trans h
    rw [pow_mul, ← sq_abs, ← pow_mul] at h2
    exact le_of_pow_le_pow_left₀ (by omega) hμ h2
  set g := Uᵀ *ᵥ f with hg
  have e1 : qf Z f = ∑ i, d i * g i ^ 2 := by
    have := hU 1
    simp only [pow_one] at this
    rw [qf, this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← hg, dotProduct]
    exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  have e2 : ∑ i, f i ^ 2 = ∑ i, g i ^ 2 := by
    have : g ⬝ᵥ g = f ⬝ᵥ f := by
      rw [hg, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, u2, one_mulVec]
    simpa [dotProduct, pow_two] using this.symm
  rw [e1, e2, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (g i))]
  exact mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)

lemma pow_sub_pow_tele (S S' : Matrix n n ℝ) (m : ℕ) : S ^ m - S' ^ m = ∑ r ∈ range m, S ^ r * (S - S') * S' ^ (m - 1 - r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
    have h : ∑ r ∈ range m, S ^ r * (S - S') * S' ^ (m - r) = (∑ r ∈ range m, S ^ r * (S - S') * S' ^ (m - 1 - r)) * S' := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun r hr => ?_
      have := mem_range.1 hr
      rw [Matrix.mul_assoc _ _ S', ← pow_succ]; congr 2; omega
    rw [h, ← ih, pow_succ, pow_succ]
    noncomm_ring

section Moments

variable (P : FinProd) (X : ∀ i, P.Ω i → Matrix n n ℝ)

/-- The sum of the chosen matrices. -/
def total (ω : P.Outcome) : Matrix n n ℝ := ∑ i, X i (ω i)

/-- Exchange of the value of a variable with an independent copy. -/
lemma expect_swap (i : P.ι) (H : P.Outcome → P.Ω i → ℝ) :
    P.expect (fun ω => ∑ a, P.p i a * H ω a) = P.expect fun ω => ∑ a, P.p i a * H (Function.update ω i a) (ω i) := by
  unfold FinProd.expect
  set σ : P.Outcome × P.Ω i → P.Outcome × P.Ω i := fun x => (Function.update x.1 i x.2, x.1 i) with hσdef
  have hσ : Function.Involutive σ := by
    rintro ⟨ω, a⟩
    simp only [hσdef, Function.update_self, Function.update_idem, Function.update_eq_self]
  have h := Equiv.sum_comp (hσ.toPerm σ) (fun x => P.weight x.1 * P.p i x.2 * H x.1 x.2)
  simp only [Function.Involutive.coe_toPerm, Fintype.sum_prod_type, hσdef] at h
  simp only [mul_sum, ← mul_assoc]
  rw [← h]
  exact sum_congr rfl fun ω _ => sum_congr rfl fun a _ => by rw [← ExpectTools.weight_update_mul]

variable {P X}

lemma total_update (ω : P.Outcome) (i : P.ι) (a : P.Ω i) : total P X ω - total P X (Function.update ω i a) = X i (ω i) - X i a := by
  unfold total
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [Function.update_self]
  · intro j _ hj; rw [Function.update_of_ne hj, sub_self]
  · simp

lemma total_symm (hX : ∀ i a, (X i a)ᵀ = X i a) (ω : P.Outcome) : (total P X ω)ᵀ = total P X ω := by
  unfold total; rw [transpose_sum]; exact sum_congr rfl fun i _ => hX _ _

lemma expect_add' (f g : P.Outcome → ℝ) : P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  simp only [FinProd.expect, mul_add, sum_add_distrib]

lemma expect_sum' {κ : Type} (s : Finset κ) (f : κ → P.Outcome → ℝ) : P.expect (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, P.expect (f k) := by
  simp only [FinProd.expect, mul_sum]; exact sum_comm

/-- One variable. -/
lemma moment_one (hX : ∀ i a, (X i a)ᵀ = X i a) (h0 : ∀ i, ∑ a, P.p i a • X i a = 0) (V : P.ι → Matrix n n ℝ)
    (hV : ∀ i a a' f, qf ((X i a - X i a') * (X i a - X i a')) f ≤ qf (V i) f) (p : ℕ) (i : P.ι) :
    P.expect (fun ω => trace (X i (ω i) * total P X ω ^ (2 * p + 1))) ≤ (2 * p + 1) * P.expect fun ω => trace (V i * total P X ω ^ (2 * p)) := by
  set S := total P X with hS
  set L := P.expect (fun ω => trace (X i (ω i) * S ω ^ (2 * p + 1))) with hL
  let H : P.Outcome → P.Ω i → ℝ := fun ω a => trace ((X i (ω i) - X i a) * S ω ^ (2 * p + 1))
  have e1 : L = P.expect fun ω => ∑ a, P.p i a * H ω a := by
    refine P.expect_congr fun ω => ?_
    simp only [H, Matrix.sub_mul, trace_sub, mul_sub, sum_sub_distrib, ← sum_mul, P.p_sum, one_mul]
    have : ∑ a, P.p i a * trace (X i a * S ω ^ (2 * p + 1)) = 0 := by
      have h := congrArg (fun M => trace (M * S ω ^ (2 * p + 1))) (h0 i)
      simpa [Finset.sum_mul, trace_sum, Matrix.smul_mul, trace_smul] using h
    rw [this, sub_zero]
  have e2 := expect_swap P i H
  rw [← e1] at e2
  have e3 : 2 * L = P.expect fun ω => ∑ a, P.p i a * trace ((S ω - S (Function.update ω i a)) * (S ω ^ (2 * p + 1) - S (Function.update ω i a) ^ (2 * p + 1))) := by
    rw [two_mul]
    nth_rw 1 [e1]
    rw [e2, ← expect_add']
    refine P.expect_congr fun ω => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_add, hS, total_update]
    simp only [H, Function.update_self]
    rw [Matrix.mul_sub, trace_sub, ← hS, sub_eq_add_neg (trace _), ← trace_neg, ← Matrix.neg_mul, neg_sub]
  let K : P.Outcome → P.Ω i → ℝ := fun ω _ => trace (V i * S ω ^ (2 * p))
  have e4 : P.expect (fun ω => ∑ a, P.p i a * K ω a) = P.expect fun ω => trace (V i * S ω ^ (2 * p)) :=
    P.expect_congr fun ω => by simp only [K]; rw [← sum_mul, P.p_sum, one_mul]
  have e5 := expect_swap P i K
  rw [e4] at e5
  have e6 : 2 * L ≤ P.expect fun ω => ∑ a, P.p i a * ((2 * p + 1) * (K ω a + K (Function.update ω i a) (ω i))) := by
    rw [e3]
    refine ExpectTools.expect_mono'' P fun ω => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (P.p_nonneg i a)
    set S1 := S ω
    set S2 := S (Function.update ω i a)
    have hD : S1 - S2 = X i (ω i) - X i a := total_update ω i a
    have s1 : S1ᵀ = S1 := total_symm hX _
    have s2 : S2ᵀ = S2 := total_symm hX _
    have sD : (S1 - S2)ᵀ = S1 - S2 := by rw [transpose_sub, s1, s2]
    rw [pow_sub_pow_tele, Finset.mul_sum, trace_sum]
    refine (sum_le_card_nsmul (range (2 * p + 1)) _ (K ω a + K (Function.update ω i a) (ω i)) fun r hr => ?_).trans (le_of_eq ?_)
    · have hr' := mem_range.1 hr
      rw [show (S1 - S2) * (S1 ^ r * (S1 - S2) * S2 ^ (2 * p + 1 - 1 - r)) = (S1 - S2) * S1 ^ r * (S1 - S2) * S2 ^ (2 * p + 1 - 1 - r) by simp only [Matrix.mul_assoc]]
      refine (trace_mix (p := p) sD s1 s2 (by omega)).trans (add_le_add ?_ ?_)
      · exact trace_mono s1 (fun f => by rw [hD]; exact hV i _ _ f) p
      · exact trace_mono s2 (fun f => by rw [hD]; exact hV i _ _ f) p
    · rw [card_range, nsmul_eq_mul]; push_cast; ring
  have e7 : P.expect (fun ω => ∑ a, P.p i a * ((2 * p + 1) * (K ω a + K (Function.update ω i a) (ω i)))) =
      2 * ((2 * p + 1) * P.expect fun ω => trace (V i * S ω ^ (2 * p))) := by
    have : ∀ ω, ∑ a, P.p i a * ((2 * p + 1) * (K ω a + K (Function.update ω i a) (ω i))) =
        (2 * p + 1) * (∑ a, P.p i a * K ω a + ∑ a, P.p i a * K (Function.update ω i a) (ω i)) := fun ω => by
      rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun a _ => by ring
    rw [P.expect_congr this, ExpectTools.expect_const_mul'', expect_add', ← e5, e4]; ring
  linarith

/-- **The recurrence of the moments.** -/
theorem moment_step (hX : ∀ i a, (X i a)ᵀ = X i a) (h0 : ∀ i, ∑ a, P.p i a • X i a = 0) (V : P.ι → Matrix n n ℝ)
    (hV : ∀ i a a' f, qf ((X i a - X i a') * (X i a - X i a')) f ≤ qf (V i) f) {v : ℝ} (hv : ∀ f, qf (∑ i, V i) f ≤ v * ∑ x, f x ^ 2) (p : ℕ) :
    P.expect (fun ω => trace (total P X ω ^ (2 * (p + 1)))) ≤ (2 * p + 1) * v * P.expect fun ω => trace (total P X ω ^ (2 * p)) := by
  have e1 : ∀ ω, trace (total P X ω ^ (2 * (p + 1))) = ∑ i, trace (X i (ω i) * total P X ω ^ (2 * p + 1)) := fun ω => by
    rw [show 2 * (p + 1) = (2 * p + 1) + 1 by ring, pow_succ']
    conv_lhs => rw [show total P X ω * total P X ω ^ (2 * p + 1) = (∑ i, X i (ω i)) * total P X ω ^ (2 * p + 1) from rfl]
    rw [Finset.sum_mul, trace_sum]
  rw [P.expect_congr e1, expect_sum']
  refine (sum_le_sum fun i _ => moment_one hX h0 V hV p i).trans ?_
  rw [← mul_sum, ← expect_sum', mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← ExpectTools.expect_const_mul'']
  refine ExpectTools.expect_mono'' P fun ω => ?_
  rw [← trace_sum, ← Finset.sum_mul]
  refine (trace_mono (M' := v • (1 : Matrix n n ℝ)) (total_symm hX ω) (fun f => (hv f).trans (le_of_eq ?_)) p).trans (le_of_eq ?_)
  · simp [qf, dotProduct, pow_two, Matrix.smul_mulVec, mul_sum, mul_left_comm]
  · rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]

variable (P) in
/-- **Choice of matrices.** Independent centred symmetric matrices, in dimension at most `exp w`: some outcome has a small sum. -/
theorem matrix_choice (hX : ∀ i a, (X i a)ᵀ = X i a) (h0 : ∀ i, ∑ a, P.p i a • X i a = 0) (V : P.ι → Matrix n n ℝ)
    (hV : ∀ i a a' f, qf ((X i a - X i a') * (X i a - X i a')) f ≤ qf (V i) f) {v : ℝ} (v0 : 0 ≤ v) (hv : ∀ f, qf (∑ i, V i) f ≤ v * ∑ x, f x ^ 2)
    {w : ℕ} (hw : 1 ≤ w) (hN : (Fintype.card n : ℝ) ≤ Real.exp w) :
    ∃ ω : P.Outcome, P.weight ω ≠ 0 ∧ ∀ f, |qf (total P X ω) f| ≤ 3 * √(v * w) * ∑ x, f x ^ 2 := by
  have h1 : ∀ p : ℕ, P.expect (fun ω => trace (total P X ω ^ (2 * p))) ≤ (2 * p * v) ^ p * Fintype.card n := by
    intro p
    induction p with
    | zero => simp [P.expect_const]
    | succ p ih =>
      refine (moment_step hX h0 V hV hv p).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
      rw [← mul_assoc, pow_succ']
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
      · push_cast; exact mul_le_mul_of_nonneg_right (by linarith) v0
      · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by push_cast; linarith) v0) _
  have w1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  obtain ⟨ω, hω, h2⟩ : ∃ ω, P.weight ω ≠ 0 ∧ trace (total P X ω ^ (2 * w)) ≤ (2 * w * v) ^ w * Fintype.card n := by
    by_contra hc
    push Not at hc
    have h3 := h1 w
    have h4 : (2 * w * v) ^ w * Fintype.card n = ∑ ω, P.weight ω * ((2 * w * v) ^ w * Fintype.card n) := by rw [← sum_mul, P.sum_weight, one_mul]
    rw [h4] at h3
    refine absurd h3 (not_le.2 ?_)
    obtain ⟨ω, -, hω⟩ := exists_ne_zero_of_sum_ne_zero (P.sum_weight.trans_ne one_ne_zero)
    refine sum_lt_sum (fun ω _ => ?_) ⟨ω, mem_univ _, ?_⟩
    · by_cases c : P.weight ω = 0
      · rw [c, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hc ω c).le (P.weight_nonneg ω)
    · exact mul_lt_mul_of_pos_left (hc ω hω) (lt_of_le_of_ne (P.weight_nonneg ω) (Ne.symm hω))
  refine ⟨ω, hω, qf_le_of_trace (total_symm hX ω) (p := w) (by omega) (by positivity) (h2.trans ?_)⟩
  have h5 : (3 * √(v * w)) ^ (2 * w) = (9 * (v * w)) ^ w := by rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have h6 : (Fintype.card n : ℝ) ≤ Real.exp 1 ^ w := by rw [← Real.exp_nat_mul, mul_one]; exact hN
  have h7 := Real.exp_one_lt_d9
  rw [h5]
  calc (2 * w * v) ^ w * (Fintype.card n : ℝ) ≤ (2 * w * v) ^ w * Real.exp 1 ^ w := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (2 * w * v * Real.exp 1) ^ w := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg v0 (by linarith : (0 : ℝ) ≤ w)]) w

end Moments

/-- A sign. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- **Choice of signs.** -/
theorem sign_choice {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Matrix n n ℝ) (hA : ∀ i, (A i)ᵀ = A i) {v : ℝ} (v0 : 0 ≤ v)
    (hv : ∀ f, ∑ i, qf (A i * A i) f ≤ v * ∑ x, f x ^ 2) {w : ℕ} (hw : 1 ≤ w) (hN : (Fintype.card n : ℝ) ≤ Real.exp w) :
    ∃ ε : ι → Bool, ∀ f, |∑ i, sgn (ε i) * qf (A i) f| ≤ 6 * √(v * w) * ∑ x, f x ^ 2 := by
  have q_smul : ∀ (c : ℝ) (M : Matrix n n ℝ) f, qf (c • M) f = c * qf M f := fun c M f => by
    rw [qf, smul_mulVec, dotProduct_smul, smul_eq_mul, qf]
  have q_sum : ∀ (M : ι → Matrix n n ℝ) f, qf (∑ i, M i) f = ∑ i, qf (M i) f := fun M f => by
    rw [qf, sum_mulVec, dotProduct_sum]; rfl
  let P : FinProd := { ι := ι, Ω := fun _ => Bool, p := fun _ _ => 1 / 2, p_nonneg := fun _ _ => by norm_num, p_sum := fun _ => by norm_num }
  let X : ∀ i : P.ι, P.Ω i → Matrix n n ℝ := fun i b => sgn b • A i
  have qn : ∀ i f, 0 ≤ qf (A i * A i) f := fun i f => by
    rw [qf, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA]
    exact sum_nonneg fun x _ => mul_self_nonneg _
  obtain ⟨ω, -, h⟩ := matrix_choice P (X := X) (fun i a => by rw [transpose_smul, hA]) (fun i => by
      rw [Fintype.sum_bool]; simp [P, X, sgn]) (fun i => (4 : ℝ) • (A i * A i)) (fun i a a' f => by
      rw [q_smul]
      have := qn i f
      cases a <;> cases a' <;> simp only [X, sgn, ← sub_smul, Matrix.smul_mul, Matrix.mul_smul, q_smul] <;> norm_num <;> linarith)
    (v := 4 * v) (by linarith) (fun f => by
      rw [q_sum]; simp only [q_smul, ← mul_sum]; have := hv f; linarith) hw hN
  refine ⟨ω, fun f => ?_⟩
  have h1 := h f
  have e : √(4 * v * w) = 2 * √(v * w) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e] at h1
  have e2 : qf (total P X ω) f = ∑ i, sgn (ω i) * qf (A i) f := by
    unfold total
    exact (q_sum _ f).trans (sum_congr rfl fun i _ => q_smul _ _ f)
  rw [e2] at h1
  linarith

end Decomp.Large
