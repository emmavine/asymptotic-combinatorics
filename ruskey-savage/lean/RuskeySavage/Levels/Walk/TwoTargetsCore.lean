module

public import RuskeySavage.Levels.Walk.LossOfNorm

@[expose] public section

/-!
# The two-target lemma: mixing, in abstract form

`Sys` collects what is used of the walk on the pieces: a bistochastic matrix that raises the level by one, `l`
pieces for each level and each parity of the entry (resp. of the exit), and the loss along two steps in both
directions. The hypotheses are symmetric under reversal (`Sys.rev`), so (ii) of the two-target lemma is (i) for the
reversed walk.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Mix

open Finset Combined Combined.Skel
open Classical

variable {ι : Type} [Fintype ι]

/-! ## Powers as matrices -/

lemma iterP_mulVec (A : ι → ι → ℝ) (j : ℕ) (f : ι → ℝ) :
    iterP A j f = (Matrix.of A ^ j).mulVec f := by
  induction j with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    rfl

lemma powM_eq (A : ι → ι → ℝ) (j : ℕ) (x y : ι) : powM A j x y = (Matrix.of A ^ j) x y := by
  unfold powM
  rw [iterP_mulVec]
  have h : indS {y} = Pi.single y (1 : ℝ) := by
    funext z; unfold indS; simp only [mem_singleton, Pi.single_apply]
  rw [h, Matrix.mulVec_single_one]; rfl

lemma powM_add (A : ι → ι → ℝ) (i j : ℕ) (x y : ι) :
    powM A (i + j) x y = ∑ z, powM A i x z * powM A j z y := by
  simp only [powM_eq]; rw [pow_add, Matrix.mul_apply]

/-- Reversal of the walk. -/
lemma powM_rev (A : ι → ι → ℝ) (j : ℕ) (x y : ι) :
    powM (fun x y => A y x) j x y = powM A j y x := by
  rw [powM_eq, powM_eq]
  have h : (Matrix.of fun x y => A y x) = (Matrix.of A).transpose := rfl
  rw [h, ← Matrix.transpose_pow]; rfl

lemma powM_succ (A : ι → ι → ℝ) (j : ℕ) (x : ι) :
    powM A (j + 1) x = push A (powM A j x) := by
  funext y
  simp only [powM_eq, push]
  rw [pow_succ, Matrix.mul_apply]
  exact sum_congr rfl fun z _ => mul_comm _ _

lemma powM_zero (A : ι → ι → ℝ) (x y : ι) : powM A 0 x y = if x = y then 1 else 0 := by
  show indS {y} x = _
  unfold indS; simp only [mem_singleton]

/-! ## Vectors on a level -/

/-- The deviation from the mean is the smallest one. -/
lemma cell_sq (S : Finset ι) {l : ℕ} (hl : 0 < l) (hS : S.card = l) (f : ι → ℝ) (μ : ℝ) :
    ∑ x ∈ S, f x ^ 2 - (∑ x ∈ S, f x) ^ 2 / l ≤ ∑ x ∈ S, (f x - μ) ^ 2 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : ∑ x ∈ S, (f x - μ) ^ 2 = ∑ x ∈ S, f x ^ 2 - 2 * μ * ∑ x ∈ S, f x + l * μ ^ 2 := by
    have : ∀ x ∈ S, (f x - μ) ^ 2 = f x ^ 2 - 2 * μ * f x + μ ^ 2 := fun x _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, hS, nsmul_eq_mul]
  rw [h1]
  have h2 : (∑ x ∈ S, f x) ^ 2 / l - 2 * μ * ∑ x ∈ S, f x + l * μ ^ 2 =
      (∑ x ∈ S, f x - l * μ) ^ 2 / l := by field_simp; ring
  have h3 : 0 ≤ (∑ x ∈ S, f x - l * μ) ^ 2 / l := by positivity
  linarith

lemma cell_mean (S : Finset ι) {l : ℕ} (hl : 0 < l) (hS : S.card = l) (f : ι → ℝ) (μ : ℝ) :
    ∑ x ∈ S, (f x - (∑ x ∈ S, f x) / l) ^ 2 ≤ ∑ x ∈ S, (f x - μ) ^ 2 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  refine le_trans (le_of_eq ?_) (cell_sq S hl hS f μ)
  set s := ∑ x ∈ S, f x with hs
  have : ∀ x ∈ S, (f x - s / l) ^ 2 = f x ^ 2 - 2 * (s / l) * f x + (s / l) ^ 2 := fun x _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, hS, nsmul_eq_mul, ← hs]
  field_simp; ring

/-- Data used in the two-target lemma. `pin`, `pout` are the parities of the entry and of the exit. -/
structure Sys (A : ι → ι → ℝ) (η : ℝ) (k l : ℕ) (lv : ι → ZMod k) (pin pout : ι → Bool) : Prop where
  nonneg : ∀ x y, 0 ≤ A x y
  row : ∀ x, ∑ y, A x y = 1
  col : ∀ y, ∑ x, A x y = 1
  step : ∀ x y, A x y ≠ 0 → lv y = lv x + 1
  cinn : ∀ i e, (univ.filter fun x => lv x = i ∧ pin x = e).card = l
  cout : ∀ i e, (univ.filter fun x => lv x = i ∧ pout x = e).card = l
  loss : ∀ v : ι → ℝ, ∃ μ μ' : ZMod k → Bool → ℝ, η * (∑ x, (push A v x - μ (lv x) (pin x)) ^ 2 +
    ∑ x, (push A v x - μ' (lv x) (pout x)) ^ 2) ≤ ∑ x, v x ^ 2 - ∑ x, push A (push A v) x ^ 2
  lossR : ∀ v : ι → ℝ, ∃ μ μ' : ZMod k → Bool → ℝ,
    η * (∑ x, (push (fun x y => A y x) v x - μ (lv x) (pin x)) ^ 2 +
      ∑ x, (push (fun x y => A y x) v x - μ' (lv x) (pout x)) ^ 2) ≤
      ∑ x, v x ^ 2 - ∑ x, push (fun x y => A y x) (push (fun x y => A y x) v) x ^ 2

variable {A : ι → ι → ℝ} {η : ℝ} {k l : ℕ} {lv : ι → ZMod k} {pin pout : ι → Bool}

/-- The reversed system: the levels change sign, entries and exits are exchanged. -/
lemma Sys.rev (S : Sys A η k l lv pin pout) :
    Sys (fun x y => A y x) η k l (fun x => -lv x) pout pin where
  nonneg x y := S.nonneg y x
  row := S.col
  col := S.row
  step x y h := by rw [S.step y x h]; ring
  cinn i e := by
    rw [← S.cout (-i) e]; congr 1; ext x; simp only [mem_filter, neg_eq_iff_eq_neg]
  cout i e := by
    rw [← S.cinn (-i) e]; congr 1; ext x; simp only [mem_filter, neg_eq_iff_eq_neg]
  loss v := by
    obtain ⟨μ, μ', h⟩ := S.lossR v
    refine ⟨fun i e => μ' (-i) e, fun i e => μ (-i) e, ?_⟩
    simp only [neg_neg]
    rw [add_comm]; exact h
  lossR v := by
    obtain ⟨μ, μ', h⟩ := S.loss v
    refine ⟨fun i e => μ' (-i) e, fun i e => μ (-i) e, ?_⟩
    simp only [neg_neg]
    rw [add_comm]; exact h

section

variable (S : Sys A η k l lv pin pout)
include S

lemma Sys.pow_nonneg (j : ℕ) (x y : ι) : 0 ≤ powM A j x y :=
  it_nonneg S.nonneg (fun v => indS_nonneg _ v) j x

lemma Sys.pow_row (j : ℕ) (x : ι) : ∑ y, powM A j x y = 1 := by
  induction j with
  | zero => simp [powM_zero]
  | succ j ih =>
    rw [powM_succ]
    unfold push
    rw [sum_comm]
    simp only [← sum_mul, S.row, one_mul]; exact ih

lemma Sys.pow_lev (j : ℕ) (x y : ι) (h : powM A j x y ≠ 0) : lv y = lv x + j := by
  induction j generalizing y with
  | zero =>
    rw [powM_zero] at h
    have : x = y := by by_contra hne; exact h (if_neg hne)
    rw [this]; simp
  | succ j ih =>
    rw [powM_succ] at h
    obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [S.step z y (left_ne_zero_of_mul hz), ih z (right_ne_zero_of_mul hz)]
    push_cast; ring

/-- Sum of a function carried by one level. -/
lemma sum_level (p : ι → Bool) (i : ZMod k) (F : ι → ℝ) (hF : ∀ x, lv x ≠ i → F x = 0) :
    ∑ x, F x = ∑ x ∈ univ.filter (fun x => lv x = i ∧ p x = true), F x +
      ∑ x ∈ univ.filter (fun x => lv x = i ∧ p x = false), F x := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : lv x = i
  · cases hp : p x <;> simp [h]
  · rw [hF x h]; simp [h]

/-- The excess of a probability on one level is at most its distance to the functions of the parity. -/
lemma Sys.excess (hl : 0 < l) {v : ι → ℝ} (h0 : ∀ x, 0 ≤ v x) (h1 : ∑ x, v x = 1) {i : ZMod k}
    (hi : ∀ x, v x ≠ 0 → lv x = i) (μ : ZMod k → Bool → ℝ) :
    ∑ x, v x ^ 2 - 1 / l ≤ ∑ x, (v x - μ (lv x) (pin x)) ^ 2 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hv : ∀ x, lv x ≠ i → v x = 0 := fun x hx => by by_contra h; exact hx (hi x h)
  have e1 := sum_level S pin i (fun x => v x ^ 2) fun x hx => by simp [hv x hx]
  have e2 := sum_level S pin i v hv
  have e3 : ∑ x ∈ univ.filter (fun x => lv x = i ∧ pin x = true), (v x - μ i true) ^ 2 +
      ∑ x ∈ univ.filter (fun x => lv x = i ∧ pin x = false), (v x - μ i false) ^ 2 ≤
      ∑ x, (v x - μ (lv x) (pin x)) ^ 2 := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases h : lv x = i
    · subst h
      cases hp : pin x <;> simp
    · simp only [h, false_and, if_false, add_zero]; exact sq_nonneg _
  have c1 := cell_sq _ hl (S.cinn i true) v (μ i true)
  have c2 := cell_sq _ hl (S.cinn i false) v (μ i false)
  set p := ∑ x ∈ univ.filter (fun x => lv x = i ∧ pin x = true), v x
  set q := ∑ x ∈ univ.filter (fun x => lv x = i ∧ pin x = false), v x
  have hp : 0 ≤ p := sum_nonneg fun x _ => h0 x
  have hq : 0 ≤ q := sum_nonneg fun x _ => h0 x
  have hpq : p + q = 1 := by rw [← e2]; exact h1
  have h2 : p ^ 2 / l + q ^ 2 / l ≤ 1 / l := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) hl'.le
  linarith

/-- The squared norm of the row does not increase. -/
lemma Sys.norm_anti (x : ι) : Antitone fun j => ∑ y, powM A j x y ^ 2 := by
  refine antitone_nat_of_succ_le fun j => ?_
  have h := loss_id S.row S.col (powM A j x)
  rw [← powM_succ] at h
  have h0 : 0 ≤ ∑ z, ∑ y, A z y * (powM A j x z - powM A (j + 1) x y) ^ 2 :=
    sum_nonneg fun z _ => sum_nonneg fun y _ => mul_nonneg (S.nonneg _ _) (sq_nonneg _)
  linarith

/-- Decay of the excess: after `2 m` steps it is at most `(1 + η)^{-m}`. -/
lemma Sys.decay (hl : 0 < l) (hη : 0 < η) (x : ι) (m : ℕ) :
    (1 + η) ^ m * (∑ y, powM A (2 * m) x y ^ 2 - 1 / l) ≤ 1 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  induction m with
  | zero =>
    have h : ∑ y, powM A (2 * 0) x y ^ 2 = 1 := by simp [powM_zero]
    rw [h, pow_zero, one_mul]
    have : (0 : ℝ) ≤ 1 / l := by positivity
    linarith
  | succ m ih =>
    obtain ⟨μ, μ', h⟩ := S.loss (powM A (2 * m) x)
    rw [← powM_succ, ← powM_succ] at h
    have h1 := S.excess hl (S.pow_nonneg (2 * m + 1) x) (S.pow_row (2 * m + 1) x)
      (S.pow_lev (2 * m + 1) x) μ
    have h2 : 0 ≤ ∑ y, (powM A (2 * m + 1) x y - μ' (lv y) (pout y)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h3 : ∑ y, powM A (2 * m + 1 + 1) x y ^ 2 ≤ ∑ y, powM A (2 * m + 1) x y ^ 2 :=
      S.norm_anti x (Nat.le_succ _)
    have h4 : (1 + η) * (∑ y, powM A (2 * m + 1 + 1) x y ^ 2 - 1 / l) ≤
        ∑ y, powM A (2 * m) x y ^ 2 - 1 / l := by
      have h5 : η * (∑ y, powM A (2 * m + 1 + 1) x y ^ 2 - 1 / l) ≤
          η * (∑ y, (powM A (2 * m + 1) x y - μ (lv y) (pin y)) ^ 2 +
            ∑ y, (powM A (2 * m + 1) x y - μ' (lv y) (pout y)) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hη.le
      linarith
    calc (1 + η) ^ (m + 1) * (∑ y, powM A (2 * (m + 1)) x y ^ 2 - 1 / l)
        = (1 + η) ^ m * ((1 + η) * (∑ y, powM A (2 * m + 1 + 1) x y ^ 2 - 1 / l)) := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]; ring
      _ ≤ (1 + η) ^ m * (∑ y, powM A (2 * m) x y ^ 2 - 1 / l) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ 1 := ih

lemma Sys.norm_le (hl : 0 < l) (hη : 0 < η) {m : ℕ} (hm : (l : ℝ) ≤ (1 + η) ^ m) {j : ℕ} (hj : 2 * m ≤ j)
    (x : ι) : ∑ y, powM A j x y ^ 2 ≤ 2 / l := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  refine (S.norm_anti x hj).trans ?_
  have h := S.decay hl hη x m
  have h1 : ∑ y, powM A (2 * m) x y ^ 2 - 1 / l ≤ 1 / l := by
    by_contra hc
    rw [not_le] at hc
    have h2 : (l : ℝ) * (1 / l) < (1 + η) ^ m * (∑ y, powM A (2 * m) x y ^ 2 - 1 / l) :=
      mul_lt_mul_of_nonneg_of_pos' hm hc (by positivity) (by positivity)
    rw [mul_one_div_cancel hl'.ne'] at h2
    linarith
  have h2 : (2 : ℝ) / l = 1 / l + 1 / l := by ring
  rw [h2]; linarith

/-- **The bound on the entries**. -/
lemma Sys.max_le (hl : 0 < l) (hη : 0 < η) {m : ℕ} (hm : (l : ℝ) ≤ (1 + η) ^ m) {s : ℕ} (hs : 4 * m ≤ s)
    (x y : ι) : powM A s x y ≤ 2 / l := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨j, rfl⟩ : ∃ j, s = 2 * m + j := ⟨s - 2 * m, by omega⟩
  rw [powM_add]
  have h1 := S.norm_le hl hη hm (j := 2 * m) le_rfl x
  have h2 := S.rev.norm_le hl hη hm (j := j) (by omega) y
  simp only [powM_rev] at h2
  have h3 : ∑ z, powM A (2 * m) x z * powM A j z y ≤
      ∑ z, (powM A (2 * m) x z ^ 2 / 2 + powM A j z y ^ 2 / 2) :=
    sum_le_sum fun z _ => by nlinarith [sq_nonneg (powM A (2 * m) x z - powM A j z y)]
  rw [sum_add_distrib, ← sum_div, ← sum_div] at h3
  linarith

/-! ## Typical arrivals -/

/-- Mean of the row `z` of `A^T` over the pieces with the level and the exit parity of `y`. -/
noncomputable def mean (A : ι → ι → ℝ) (l : ℕ) (lv : ι → ZMod k) (pout : ι → Bool) (T : ℕ) (z y : ι) : ℝ :=
  (∑ y' ∈ univ.filter (fun y' => lv y' = lv y ∧ pout y' = pout y), powM A T z y') / l

/-- Deviation of the column `y`. -/
noncomputable def dev (A : ι → ι → ℝ) (l : ℕ) (lv : ι → ZMod k) (pout : ι → Bool) (T : ℕ) (y : ι) : ℝ :=
  ∑ z, (powM A T z y - mean A l lv pout T z y) ^ 2

/-- Total deviation of the columns. -/
lemma Sys.dev_sum [NeZero k] (hl : 0 < l) (hη : 0 < η) (T : ℕ) :
    η * ∑ y, dev A l lv pout (T + 1) y ≤
      ∑ z, ∑ y, powM A T z y ^ 2 - ∑ z, ∑ y, powM A (T + 2) z y ^ 2 := by
  unfold dev
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun z _ => ?_
  obtain ⟨μ, μ', h⟩ := S.loss (powM A T z)
  rw [← powM_succ, ← powM_succ] at h
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left ?_ hη.le
  have h0 : 0 ≤ ∑ y, (powM A (T + 1) z y - μ (lv y) (pin y)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (le_add_of_nonneg_left h0)
  -- cell by cell
  rw [← sum_fiberwise (s := univ) (g := fun y => (lv y, pout y)),
    ← sum_fiberwise (s := univ) (g := fun y => (lv y, pout y))
      (f := fun y => (powM A (T + 1) z y - μ' (lv y) (pout y)) ^ 2)]
  refine sum_le_sum fun c _ => ?_
  have hc : (univ.filter fun y => (lv y, pout y) = c) = univ.filter fun y => lv y = c.1 ∧ pout y = c.2 := by
    ext y; simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
  rw [hc]
  have h1 := cell_mean _ hl (S.cout c.1 c.2) (powM A (T + 1) z) (μ' c.1 c.2)
  refine le_trans (le_of_eq (sum_congr rfl fun y hy => ?_))
    (h1.trans (le_of_eq (sum_congr rfl fun y hy => ?_)))
  · obtain ⟨-, h2, h3⟩ := mem_filter.1 hy
    unfold mean; rw [h2, h3]
  · obtain ⟨-, h2, h3⟩ := mem_filter.1 hy
    rw [h2, h3]

/-- The two means of opposite parities add up to `1 / l` on the right level. -/
lemma Sys.mean_add (T : ℕ) (z y y' : ι) (h1 : lv y = lv z + T) (h2 : lv y' = lv y)
    (h3 : pout y ≠ pout y') : mean A l lv pout T z y + mean A l lv pout T z y' = 1 / l := by
  unfold mean
  rw [← add_div]
  congr 1
  rw [h2, ← S.pow_row T z, sum_level S pout (lv y) (powM A T z) fun x hx => by
    by_contra h; exact hx ((S.pow_lev T z x h).trans h1.symm)]
  cases hp : pout y <;> cases hp' : pout y'
  · exact absurd (hp.trans hp'.symm) h3
  · rw [add_comm]
  · rfl
  · exact absurd (hp.trans hp'.symm) h3

/-- **The two-target lemma (i)**: a start and two typical arrivals of opposite exit parities. -/
theorem Sys.choice (hl : 0 < l) {T b : ℕ} (hb : 2 * T ≤ b)
    (hN : ∀ j ≥ T, ∀ x, ∑ y, powM A j x y ^ 2 ≤ 2 / l) {x y y' : ι} {ζ : ℝ} (hζ : ζ ≤ 1 / 128)
    (hy : dev A l lv pout T y ≤ ζ / l) (hy' : dev A l lv pout T y' ≤ ζ / l)
    (h1 : lv y = lv x + b) (h2 : lv y' = lv x + b) (h3 : pout y ≠ pout y') :
    1 / (4 * (l : ℝ)) ≤ powM A b x y ∨ 1 / (4 * (l : ℝ)) ≤ powM A b x y' := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨j, rfl⟩ : ∃ j, b = j + T := ⟨b - T, by omega⟩
  have hj : T ≤ j := by omega
  -- a column is close to its mean, tested on the row of `j` steps
  have key : ∀ y, dev A l lv pout T y ≤ ζ / l →
      |∑ z, powM A j x z * (powM A T z y - mean A l lv pout T z y)| ≤ 1 / (8 * l) := by
    intro y hy
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc (∑ z, powM A j x z * (powM A T z y - mean A l lv pout T z y)) ^ 2
        ≤ (∑ z, powM A j x z ^ 2) * ∑ z, (powM A T z y - mean A l lv pout T z y) ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ 2 / l * (ζ / l) := mul_le_mul (hN j hj x) hy (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ 2 / l * ((1 / 128) / l) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hζ hl'.le) (by positivity)
      _ = (1 / (8 * l)) ^ 2 := by field_simp; norm_num
  have e1 : ∀ y, powM A (j + T) x y = ∑ z, powM A j x z * (powM A T z y - mean A l lv pout T z y) +
      ∑ z, powM A j x z * mean A l lv pout T z y := fun y => by
    rw [powM_add, ← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
  have e2 : ∑ z, powM A j x z * mean A l lv pout T z y + ∑ z, powM A j x z * mean A l lv pout T z y' =
      1 / l := by
    rw [← sum_add_distrib]
    calc _ = ∑ z, powM A j x z * (1 / l) := sum_congr rfl fun z _ => by
          by_cases hz : powM A j x z = 0
          · rw [hz]; ring
          · rw [← mul_add, S.mean_add T z y y' (by rw [h1, S.pow_lev j x z hz]; push_cast; ring)
              (h2.trans h1.symm) h3]
      _ = 1 / l := by rw [← sum_mul, S.pow_row, one_mul]
  have h4 := abs_le.1 (key y hy)
  have h5 := abs_le.1 (key y' hy')
  have e3 : (1 : ℝ) / (8 * l) = 1 / l / 8 := by field_simp
  have e4 : (1 : ℝ) / (4 * l) = 1 / l / 4 := by field_simp
  rw [e3] at h4 h5
  rw [e4]
  by_contra hc
  push Not at hc
  have h6 := e1 y
  have h7 := e1 y'
  have h8 : (0 : ℝ) < 1 / l := by positivity
  linarith [hc.1, hc.2, h4.1, h5.1]

end

/-- Number of columns with a large deviation. -/
lemma few_bad {f : ι → ℝ} (h0 : ∀ y, 0 ≤ f y) {δ θ : ℝ} (h : ∑ y, f y ≤ δ) :
    ((univ.filter fun y => θ < f y).card : ℝ) * θ ≤ δ := by
  refine le_trans ?_ h
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun y hy => (mem_filter.1 hy).2.le).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => h0 y

/-- **The two-target lemma, abstract form.** -/
theorem Sys.mix [NeZero k] (S : Sys A η k l lv pin pout) (hl : 0 < l) (hη : 0 < η)
    (hcard : Fintype.card ι = 2 * k * l) {m K : ℕ} (hm : (l : ℝ) ≤ (1 + η) ^ m) (hK : 0 < K) {δ ζ : ℝ}
    (hKδ : 8 * k ≤ η * δ * K) (hζ : ζ ≤ 1 / 128) :
    ∃ (T : ℕ) (Typ : Finset ι), 1 ≤ T ∧ T ≤ 4 * m + K ∧
      ((univ \ Typ).card : ℝ) * ζ ≤ 2 * l * δ ∧ (∀ s ≥ T, ∀ x y, powM A s x y ≤ 2 / l) ∧
      ∀ b, 2 * T ≤ b →
        (∀ x, ∀ y ∈ Typ, ∀ y' ∈ Typ, lv y = lv x + b → lv y' = lv x + b → pout y ≠ pout y' →
          1 / (4 * (l : ℝ)) ≤ powM A b x y ∨ 1 / (4 * (l : ℝ)) ≤ powM A b x y') ∧
        ∀ y, ∀ x ∈ Typ, ∀ x' ∈ Typ, lv y = lv x + b → lv y = lv x' + b → pin x ≠ pin x' →
          1 / (4 * (l : ℝ)) ≤ powM A b x y ∨ 1 / (4 * (l : ℝ)) ≤ powM A b x' y := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  -- the energies
  let f : ℕ → ℝ := fun j => ∑ z, ∑ y, powM A j z y ^ 2
  have hf0 : ∀ j, 0 ≤ f j := fun j => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hf : ∀ j ≥ 2 * m, f j ≤ 4 * k := fun j hj => by
    calc f j ≤ ∑ _z : ι, (2 : ℝ) / l := sum_le_sum fun z _ => S.norm_le hl hη hm hj z
      _ = 4 * k := by
          rw [sum_const, card_univ, hcard, nsmul_eq_mul]; push_cast; field_simp; ring
  -- a time with a small loss
  obtain ⟨i, hi, hloss⟩ : ∃ i ∈ range K, f (4 * m + i) - f (4 * m + i + 2) ≤ η * δ := by
    by_contra hc
    push Not at hc
    have h1 : ∑ i ∈ range K, (f (4 * m + i) - f (4 * m + i + 2)) =
        f (4 * m) + f (4 * m + 1) - f (4 * m + K) - f (4 * m + K + 1) := by
      have h2 : ∀ K : ℕ, ∑ i ∈ range K, (f (4 * m + i) - f (4 * m + i + 2)) =
          f (4 * m) + f (4 * m + 1) - f (4 * m + K) - f (4 * m + K + 1) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [sum_range_succ, ih, show 4 * m + (K + 1) = 4 * m + K + 1 by ring,
            show 4 * m + K + 1 + 1 = 4 * m + K + 2 by ring]
          ring
      exact h2 K
    have h3 : ∑ _i ∈ range K, η * δ < ∑ i ∈ range K, (f (4 * m + i) - f (4 * m + i + 2)) :=
      sum_lt_sum_of_nonempty ⟨0, mem_range.2 hK⟩ hc
    rw [sum_const, card_range, nsmul_eq_mul, h1] at h3
    linarith [hf (4 * m) (by omega), hf (4 * m + 1) (by omega), hf0 (4 * m + K), hf0 (4 * m + K + 1)]
  have hiK := mem_range.1 hi
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * m + i + 1 := ⟨_, rfl⟩
  have hdev : ∑ y, dev A l lv pout T y ≤ δ := by
    have h1 := S.dev_sum hl hη (4 * m + i)
    rw [← hT] at h1
    exact le_of_mul_le_mul_left (h1.trans hloss) hη
  have hdev' : ∑ x, dev (fun x y => A y x) l (fun x => -lv x) pin T x ≤ δ := by
    have h1 := S.rev.dev_sum hl hη (4 * m + i)
    rw [← hT] at h1
    simp only [powM_rev] at h1
    rw [sum_comm, sum_comm (f := fun z y => powM A (4 * m + i + 2) y z ^ 2)] at h1
    exact le_of_mul_le_mul_left (h1.trans hloss) hη
  have hd0 : ∀ y, 0 ≤ dev A l lv pout T y := fun y => sum_nonneg fun _ _ => sq_nonneg _
  have hd0' : ∀ y, 0 ≤ dev (fun x y => A y x) l (fun x => -lv x) pin T y := fun y =>
    sum_nonneg fun _ _ => sq_nonneg _
  let Typ : Finset ι := univ.filter fun y => dev A l lv pout T y ≤ ζ / l ∧
    dev (fun x y => A y x) l (fun x => -lv x) pin T y ≤ ζ / l
  refine ⟨T, Typ, by omega, by omega, ?_, fun s hs x y => S.max_le hl hη hm (by omega) x y, fun b hb =>
    ⟨fun x y hy y' hy' h1 h2 h3 => ?_, fun y x hx x' hx' h1 h2 h3 => ?_⟩⟩
  · -- number of exceptions
    have h1 : univ \ Typ ⊆ (univ.filter fun y => ζ / l < dev A l lv pout T y) ∪
        univ.filter fun y => ζ / l < dev (fun x y => A y x) l (fun x => -lv x) pin T y := by
      intro y hy
      have h2 : ¬ (dev A l lv pout T y ≤ ζ / l ∧
        dev (fun x y => A y x) l (fun x => -lv x) pin T y ≤ ζ / l) := fun h =>
          (mem_sdiff.1 hy).2 (mem_filter.2 ⟨mem_univ y, h⟩)
      rw [mem_union, mem_filter, mem_filter]
      rcases not_and_or.1 h2 with h | h
      · exact Or.inl ⟨mem_univ y, not_le.1 h⟩
      · exact Or.inr ⟨mem_univ y, not_le.1 h⟩
    have h2 := few_bad hd0 (θ := ζ / l) hdev
    have h3 := few_bad hd0' (θ := ζ / l) hdev'
    have hδ : 0 ≤ δ := (sum_nonneg fun y _ => hd0 y).trans hdev
    rcases le_or_gt ζ 0 with hz | hz
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz).trans (by positivity)
    have h4 : ((univ \ Typ).card : ℝ) ≤ (univ.filter fun y => ζ / l < dev A l lv pout T y).card +
        (univ.filter fun y => ζ / l < dev (fun x y => A y x) l (fun x => -lv x) pin T y).card := by
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    have h5 : ((univ \ Typ).card : ℝ) * (ζ / l) ≤ 2 * δ := by
      refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
      rw [add_mul]; linarith
    calc ((univ \ Typ).card : ℝ) * ζ = ((univ \ Typ).card : ℝ) * (ζ / l) * l := by field_simp
      _ ≤ 2 * δ * l := mul_le_mul_of_nonneg_right h5 hl'.le
      _ = _ := by ring
  · exact S.choice hl hb (fun j hj x => S.norm_le hl hη hm (by omega) x) hζ
      (mem_filter.1 hy).2.1 (mem_filter.1 hy').2.1 h1 h2 h3
  · have h := S.rev.choice hl hb (fun j hj x => S.rev.norm_le hl hη hm (by omega) x) hζ (x := y)
      (mem_filter.1 hx).2.2 (mem_filter.1 hx').2.2 (by rw [h1]; ring) (by rw [h2]; ring) h3
    simpa only [powM_rev] using h

end Combined.Mix
