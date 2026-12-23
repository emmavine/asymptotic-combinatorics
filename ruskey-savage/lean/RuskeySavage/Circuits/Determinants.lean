module

public import RuskeySavage.Circuits.LoopErasure

@[expose] public section

/-!
# Determinants and traces (the determinant lemma), and the generating function of the loop erasure

`gfM A z = ∑ z^k A^k` inverts `1 - z A`. `log det (1 - z A) = -∑ z^k tr(A^k)/k` is proved by differentiation.
The cofactor identity turns the product of the Green functions met in the loop erasure into a ratio of two
determinants (the loop-erasure lemma).
-/

set_option linter.unusedSectionVars false

namespace Combined.Circuits

open Finset Matrix

variable {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}

noncomputable def gfM (A : Matrix α α ℝ) (z : ℝ) : Matrix α α ℝ :=
  Matrix.of fun x y => ∑' k, z ^ k * (A ^ k) x y

lemma Sub.abs_term (h : Sub A) (z : ℝ) (k : ℕ) (x y : α) : ‖z ^ k * (A ^ k) x y‖ ≤ |z| ^ k := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ((h.pow k).nonneg x y)]
  exact mul_le_of_le_one_right (by positivity) ((h.pow k).le_one x y)

lemma Sub.summable (h : Sub A) {z : ℝ} (hz : |z| < 1) (x y : α) :
    Summable fun k => z ^ k * (A ^ k) x y :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hz) fun k => h.abs_term z k x y

lemma one_sub_mul_gfM (h : Sub A) {z : ℝ} (hz : |z| < 1) : (1 - z • A) * gfM A z = 1 := by
  ext x y
  rw [Matrix.sub_mul, one_mul, Matrix.sub_apply, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  have h1 : z * ∑ w, A x w * gfM A z w y = ∑' k, z ^ (k + 1) * (A ^ (k + 1)) x y := by
    simp only [gfM, Matrix.of_apply, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun w _ => (h.summable hz w y).mul_left _, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ_apply, mul_sum, mul_sum]
    exact sum_congr rfl fun w _ => by ring
  rw [h1]
  simp only [gfM, Matrix.of_apply]
  rw [(h.summable hz x y).tsum_eq_zero_add]
  simp

lemma det_ne (h : Sub A) {z : ℝ} (hz : |z| < 1) : (1 - z • A).det ≠ 0 := by
  have := congrArg Matrix.det (one_sub_mul_gfM h hz)
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact left_ne_zero_of_mul_eq_one this

lemma adjugate_eq (h : Sub A) {z : ℝ} (hz : |z| < 1) :
    (1 - z • A).adjugate = (1 - z • A).det • gfM A z := by
  have h1 := congrArg (fun X => (1 - z • A).adjugate * X) (one_sub_mul_gfM h hz)
  simp only [mul_one, ← Matrix.mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul] at h1
  exact h1.symm

/-- **Cofactor formula**, for a principal submatrix. -/
lemma cofactor (h : Sub A) {z : ℝ} (hz : |z| < 1) {S : Finset α} {v : α} (hv : v ∈ S) :
    (1 - z • res A (S.erase v)).det = (1 - z • res A S).det * gfM (res A S) z v v := by
  set M := 1 - z • res A S with hM
  set N := M.updateRow v (Pi.single v 1) with hN
  have e1 : (1 - z • res A (S.erase v)) = N.updateCol v (Pi.single v 1) := by
    ext x y
    rw [Matrix.updateCol_apply]
    by_cases hy : y = v
    · subst hy
      by_cases hx : x = y
      · subst hx; simp [res_apply]
      · simp [hx, res_apply, Pi.single_eq_of_ne hx]
    · rw [if_neg hy, hN, Matrix.updateRow_apply]
      by_cases hx : x = v
      · subst hx
        simp [hy, res_apply, Matrix.one_apply_ne (Ne.symm hy), Pi.single_eq_of_ne hy]
      · simp [hM, hx, hy, res_apply, mem_erase]
  have e2 : N.adjugate v v = N.det := by
    rw [Matrix.adjugate_apply, hN, Matrix.updateRow_idem]
  have e3 : (N.updateCol v (Pi.single v 1)).det = N.adjugate v v := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_single_one]
    rfl
  have e4 : N.det = M.adjugate v v := by rw [Matrix.adjugate_apply]
  rw [e1, e3, e2, e4, adjugate_eq (h.res S) hz]
  rfl

/-! ## Logarithm of the determinant -/

lemma hasDerivAt_det (A : Matrix α α ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (1 - s • A).det) (-((1 - s • A).adjugate * A).trace) s := by
  have h1 : ∀ x y : α, HasDerivAt (fun s : ℝ => (1 - s • A) x y) (-(A x y)) s := by
    intro x y
    have := ((hasDerivAt_id s).mul_const (A x y)).const_sub ((1 : Matrix α α ℝ) x y)
    simpa using this
  have h2 : ∀ σ : Equiv.Perm α, HasDerivAt
      (fun s : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (1 - s • A) (σ i) i)
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ i, (∏ j ∈ univ.erase i, (1 - s • A) (σ j) j) • (-(A (σ i) i))) s :=
    fun σ => (HasDerivAt.fun_finsetProd fun i _ => h1 (σ i) i).const_mul _
  have h3 := HasDerivAt.fun_sum (u := univ) fun σ (_ : σ ∈ univ) => h2 σ
  have h4 : ∀ i, ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ j ∈ univ.erase i, (1 - s • A) (σ j) j) • (-(A (σ i) i))) =
      ((1 - s • A).updateCol i fun x => -(A x i)).det := by
    intro i
    rw [Matrix.det_apply']
    refine sum_congr rfl fun σ _ => ?_
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ i), Matrix.updateCol_self, smul_eq_mul, mul_comm]
    congr 1
    exact prod_congr rfl fun j hj => (Matrix.updateCol_ne (ne_of_mem_erase hj)).symm
  have h5 : ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ univ.erase i, (1 - s • A) (σ j) j) • (-(A (σ i) i)) =
      -((1 - s • A).adjugate * A).trace := by
    simp only [mul_sum]
    rw [sum_comm, sum_congr rfl fun i _ => h4 i, Matrix.trace, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.diag_apply, Matrix.mul_apply,
      ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h5] at h3
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => Matrix.det_apply' _)

/-- `∑ z^(k+1) tr(A^(k+1)) / (k+1)`. -/
noncomputable def logS (A : Matrix α α ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ (k + 1) * (A ^ (k + 1)).trace / (k + 1)

lemma Sub.trace_nonneg (h : Sub A) (k : ℕ) : 0 ≤ (A ^ k).trace :=
  sum_nonneg fun x _ => (h.pow k).nonneg x x

lemma Sub.trace_le (h : Sub A) (k : ℕ) : (A ^ k).trace ≤ Fintype.card α := by
  refine (sum_le_sum fun x _ => (h.pow k).le_one x x).trans_eq ?_
  simp

/-- **Trace formula for the logarithm of the determinant**. -/
theorem log_det (h : Sub A) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.log (1 - z • A).det = -logS A z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz1
  have hr0 : 0 < r := hz0.trans_lt hzr
  have hr : |r| < 1 := by rwa [abs_of_pos hr0]
  have hmem : ∀ s ∈ Set.Ioo (-r) r, |s| < 1 := fun s hs => (abs_lt.2 ⟨hs.1, hs.2⟩).trans hr1
  have hbound : ∀ (k : ℕ) (s : ℝ), s ∈ Set.Ioo (-r) r →
      ‖s ^ k * (A ^ (k + 1)).trace‖ ≤ r ^ k * Fintype.card α := by
    intro k s hs
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (h.trace_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.2 ⟨hs.1, hs.2⟩).le _) (h.trace_le _)
      (h.trace_nonneg _) (by positivity)
  have hP : ∀ s ∈ Set.Ioo (-r) r, HasDerivAt (logS A) (∑' k, s ^ k * (A ^ (k + 1)).trace) s := by
    intro s hs
    refine hasDerivAt_tsum_of_isPreconnected (u := fun (k : ℕ) => r ^ k * Fintype.card α)
      (g := fun (k : ℕ) (s : ℝ) => s ^ (k + 1) * (A ^ (k + 1)).trace / (k + 1))
      (g' := fun (k : ℕ) (s : ℝ) => s ^ k * (A ^ (k + 1)).trace) (t := Set.Ioo (-r) r) (y₀ := 0)
      ((summable_geometric_of_lt_one hr0.le hr1).mul_right _) isOpen_Ioo isPreconnected_Ioo
      (fun k s _ => ?_) hbound ⟨by linarith, hr0⟩ ?_ hs
    · have := ((hasDerivAt_pow (k + 1) s).mul_const ((A ^ (k + 1)).trace)).div_const ((k : ℝ) + 1)
      refine this.congr_deriv ?_
      push_cast
      field_simp
    · exact summable_zero.congr fun k => by simp
  have hg : ∀ s, |s| < 1 → ((1 - s • A).adjugate * A).trace =
      (1 - s • A).det * ∑' k, s ^ k * (A ^ (k + 1)).trace := by
    intro s hs
    rw [adjugate_eq h hs, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have e1 : (gfM A s * A).trace = ∑ x, ∑ y, ∑' k, s ^ k * (A ^ k) x y * A y x := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gfM, Matrix.of_apply, tsum_mul_right]
    have hs' : ∀ x y, Summable fun k => s ^ k * (A ^ k) x y * A y x := fun x y =>
      (h.summable hs x y).mul_right _
    rw [e1]
    simp only [← Summable.tsum_finsetSum fun y _ => hs' _ y]
    rw [← Summable.tsum_finsetSum fun x _ => summable_sum fun y _ => hs' x y]
    refine tsum_congr fun k => ?_
    rw [Matrix.trace, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, pow_succ, Matrix.mul_apply, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have hF : ∀ s ∈ Set.Ioo (-r) r,
      HasDerivAt (fun s => Real.log (1 - s • A).det + logS A s) 0 s := by
    intro s hs
    have h1 := ((hasDerivAt_det A s).log (det_ne h (hmem s hs))).add (hP s hs)
    refine h1.congr_deriv ?_
    rw [hg s (hmem s hs), neg_div, mul_div_cancel_left₀ _ (det_ne h (hmem s hs))]
    ring
  have hc := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun s hs => (hF s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hF s hs).deriv) (x := z) (y := 0) ⟨by linarith, hzr⟩ ⟨by linarith, hr0⟩
  have h0 : logS A 0 = 0 := by simp [logS]
  rw [h0, zero_smul, sub_zero, Matrix.det_one, Real.log_one, add_zero] at hc
  linarith

/-! ## Traces of a principal submatrix -/

lemma pow_sub_pow_eq (X Y : Matrix α α ℝ) (i : ℕ) :
    X ^ i - Y ^ i = ∑ s ∈ range i, X ^ s * (X - Y) * Y ^ (i - 1 - s) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have : ∑ s ∈ range i, X ^ s * (X - Y) * Y ^ (i - s) =
        (∑ s ∈ range i, X ^ s * (X - Y) * Y ^ (i - 1 - s)) * Y := by
      rw [sum_mul]
      refine sum_congr rfl fun s hs => ?_
      have := mem_range.1 hs
      rw [mul_assoc _ (Y ^ (i - 1 - s)), ← pow_succ, show i - 1 - s + 1 = i - s by omega]
    rw [this, ← ih, sub_mul, mul_sub, ← pow_succ, ← pow_succ]
    abel

/-- `0 ≤ tr(A^i) - tr(A_S^i) ≤ 2 i ∑_{v ∉ S} (A^i)_{vv}`. -/
lemma trace_diff (h : Sub A) (S : Finset α) (i : ℕ) (hi : 1 ≤ i) :
    0 ≤ (A ^ i).trace - (res A S ^ i).trace ∧
      (A ^ i).trace - (res A S ^ i).trace ≤ 2 * i * ∑ v ∈ Sᶜ, (A ^ i) v v := by
  have hR := (h.res S).nonneg
  refine ⟨sub_nonneg.2 (sum_le_sum fun x _ => pow_mono hR (res_le h S) i x x), ?_⟩
  set D := A - res A S with hD
  have hD0 : ∀ x y, 0 ≤ D x y := fun x y => by
    rw [hD, Matrix.sub_apply]; exact sub_nonneg.2 (res_le h S x y)
  have hDle : ∀ x y, D x y ≤ (if x ∈ Sᶜ then A x y else 0) + (if y ∈ Sᶜ then A x y else 0) := by
    intro x y
    rw [hD, Matrix.sub_apply, res_apply]
    have := h.nonneg x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy, this]
  have key : (D * A ^ (i - 1)).trace ≤ 2 * ∑ v ∈ Sᶜ, (A ^ i) v v := by
    have hp : ∀ x, (A ^ i) x x = ∑ y, A x y * (A ^ (i - 1)) y x := fun x => by
      rw [← pow_succ_apply, Nat.sub_add_cancel hi]
    have hp' : ∀ y, (A ^ i) y y = ∑ x, (A ^ (i - 1)) y x * A x y := fun y => by
      rw [← Matrix.mul_apply, ← pow_succ, Nat.sub_add_cancel hi]
    have hE : ∀ x y, 0 ≤ (A ^ (i - 1)) x y := (h.pow _).nonneg
    calc (D * A ^ (i - 1)).trace = ∑ x, ∑ y, D x y * (A ^ (i - 1)) y x := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ ≤ ∑ x, ∑ y, ((if x ∈ Sᶜ then A x y * (A ^ (i - 1)) y x else 0) +
            (if y ∈ Sᶜ then (A ^ (i - 1)) y x * A x y else 0)) := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          refine (mul_le_mul_of_nonneg_right (hDle x y) (hE y x)).trans_eq ?_
          rw [add_mul, ite_mul, ite_mul, zero_mul, mul_comm (A x y)]
      _ = ∑ v ∈ Sᶜ, (A ^ i) v v + ∑ v ∈ Sᶜ, (A ^ i) v v := by
          simp only [sum_add_distrib]
          congr 1
          · rw [sum_congr rfl fun x (_ : x ∈ univ) => (show (∑ y, if x ∈ Sᶜ then
                A x y * (A ^ (i - 1)) y x else 0) = if x ∈ Sᶜ then (A ^ i) x x else 0 by
              split_ifs
              · rw [hp]
              · simp), sum_ite_mem, univ_inter]
          · rw [sum_comm, sum_congr rfl fun y (_ : y ∈ univ) => (show (∑ x, if y ∈ Sᶜ then
                (A ^ (i - 1)) y x * A x y else 0) = if y ∈ Sᶜ then (A ^ i) y y else 0 by
              split_ifs
              · rw [hp']
              · simp), sum_ite_mem, univ_inter]
      _ = _ := by ring
  rw [← Matrix.trace_sub, pow_sub_pow_eq, Matrix.trace_sum, ← hD]
  refine (sum_le_sum (g := fun _ => 2 * ∑ v ∈ Sᶜ, (A ^ i) v v) fun s hs => ?_).trans_eq ?_
  · have hsi := mem_range.1 hs
    have h1 : (A ^ s * D * res A S ^ (i - 1 - s)).trace ≤ (A ^ s * D * A ^ (i - 1 - s)).trace := by
      refine sum_le_sum fun x _ => ?_
      rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply]
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (pow_mono hR (res_le h S) _ _ _) ?_
      rw [Matrix.mul_apply]
      exact sum_nonneg fun w _ => mul_nonneg ((h.pow s).nonneg _ _) (hD0 _ _)
    refine h1.trans (le_trans (le_of_eq ?_) key)
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add, Matrix.trace_mul_comm,
      show i - 1 - s + s = i - 1 by omega]
  · rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ## Generating function of the loop erasure -/

/-- `∑ z^(length of the walk) × weight` over the walks with loop erasure `c`. -/
noncomputable def gen (A : Matrix α α ℝ) (u : α) (z : ℝ) (c : List α) (S : Finset α) : ℝ :=
  ∑' t, z ^ (t + c.length) * coef A u c S t

/-- Weight of the circuit itself, closing at `u`. -/
def wl (A : Matrix α α ℝ) (u : α) (z : ℝ) : List α → ℝ
  | [] => 1
  | [v] => z * A v u
  | v :: y :: c => z * A v y * wl A u z (y :: c)

lemma wl_nonneg (h : Sub A) (u : α) {z : ℝ} (hz : 0 ≤ z) (c : List α) : 0 ≤ wl A u z c := by
  induction c with
  | nil => exact zero_le_one
  | cons v c ih =>
    cases c with
    | nil => exact mul_nonneg hz (h.nonneg _ _)
    | cons y c => exact mul_nonneg (mul_nonneg hz (h.nonneg _ _)) ih

lemma coef_le_hit (h : Sub A) (u : α) {S : Finset α} {v : α} (hv : v ∈ S) {c : List α}
    (hc : c ∈ paths S v) (t : ℕ) : coef A u c S t ≤ 1 := by
  have h1 := sum_term (A := A) u S v hv (t + c.length)
  have h2 : term A u S (t + c.length) c ≤ hit A S u v (t + c.length) := by
    rw [← h1]
    refine single_le_sum (fun d _ => ?_) hc
    unfold term
    split_ifs <;> [exact coef_nonneg h _ _ _ _; exact le_rfl]
  rw [term, if_pos (by omega), Nat.add_sub_cancel] at h2
  have hlen : 1 ≤ t + c.length := by
    have : c ≠ [] := fun e => by simpa [e] using (mem_paths.1 hc).1
    have := List.length_pos_iff.2 this
    omega
  exact h2.trans ((hit_le h S u v hlen).trans ((h.pow _).le_one _ _))

lemma summable_gen (h : Sub A) (u : α) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {S : Finset α} {v : α}
    (hv : v ∈ S) {c : List α} (hc : c ∈ paths S v) :
    Summable fun t => z ^ (t + c.length) * coef A u c S t := by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hz0 _) (coef_nonneg h _ _ _ _))
    (fun t => ?_) (summable_geometric_of_lt_one hz0 hz1)
  calc z ^ (t + c.length) * coef A u c S t ≤ z ^ t * 1 :=
        mul_le_mul (pow_le_pow_of_le_one hz0 hz1.le (by omega)) (coef_le_hit h u hv hc t)
          (coef_nonneg h _ _ _ _) (pow_nonneg hz0 _)
    _ = z ^ t := mul_one _

lemma gen_nonneg (h : Sub A) (u : α) {z : ℝ} (hz0 : 0 ≤ z) (c : List α) (S : Finset α) :
    0 ≤ gen A u z c S :=
  tsum_nonneg fun _ => mul_nonneg (pow_nonneg hz0 _) (coef_nonneg h _ _ _ _)

/-- **Loop erasure**: the generating function is a ratio of two determinants. -/
theorem gen_eq (h : Sub A) (u : α) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (c : List α) :
    ∀ (S : Finset α) (v : α), v ∈ S → c ∈ paths S v →
      gen A u z c S * (1 - z • res A S).det =
        wl A u z c * (1 - z • res A (S \ c.toFinset)).det := by
  have hz : |z| < 1 := by rwa [abs_of_nonneg hz0]
  induction c with
  | nil => intro S v _ hc; simpa using (mem_paths.1 hc).1
  | cons a c ih =>
    intro S v hv hc
    obtain ⟨h1, h2, h3⟩ := mem_paths.1 hc
    obtain rfl : a = v := by simpa using h1
    cases c with
    | nil =>
      have e : gen A u z [a] S = z * A a u * gfM (res A S) z a a := by
        simp only [gen, gfM, Matrix.of_apply, coef, List.length_singleton, ← tsum_mul_left]
        exact tsum_congr fun t => by ring
      have e' : S \ [a].toFinset = S.erase a := by
        ext; simp [and_comm]
      rw [e, e', cofactor h hz hv, wl]
      ring
    | cons y c =>
      have hy : y ∈ S.erase a := mem_erase.2
        ⟨fun e => (List.nodup_cons.1 h2).1 (by simp [e]), h3 y (by simp)⟩
      have hc' : y :: c ∈ paths (S.erase a) y := mem_paths.2
        ⟨rfl, (List.nodup_cons.1 h2).2, fun x hx => mem_erase.2
          ⟨fun e => (List.nodup_cons.1 h2).1 (e ▸ hx), h3 x (List.mem_cons_of_mem _ hx)⟩⟩
      have e : gen A u z (a :: y :: c) S =
          z * A a y * (gfM (res A S) z a a * gen A u z (y :: c) (S.erase a)) := by
        have s1 : Summable fun j => ‖z ^ j * (res A S ^ j) a a‖ :=
          ((h.res S).summable hz a a).norm
        have s2 := (summable_gen h u hz0 hz1 hy hc').norm
        simp only [gen, gfM, Matrix.of_apply]
        rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s1 s2, ← tsum_mul_left]
        refine tsum_congr fun t => ?_
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun j k => z ^ j * (res A S ^ j) a a * (z ^ (k + (y :: c).length) *
            coef A u (y :: c) (S.erase a) k)), coef]
        simp only [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
        have : t + (a :: y :: c).length = j + (t - j + (y :: c).length) + 1 := by
          rw [List.length_cons (a := a)]; omega
        rw [this, pow_succ, pow_add]
        ring
      have eS : (S.erase a) \ (y :: c).toFinset = S \ (a :: y :: c).toFinset := by
        ext x
        simp only [List.toFinset_cons, mem_sdiff, mem_erase, mem_insert]
        tauto
      have := ih (S.erase a) y hy hc'
      rw [eS, cofactor h hz hv] at this
      rw [e, wl]
      linear_combination z * A a y * this

end Combined.Circuits
