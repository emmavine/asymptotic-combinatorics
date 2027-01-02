module

public import Duplex.Law.Uniform

@[expose] public section

/-!
# No cancellation at a stationary point

The sum of the phases of all copies is close to an integer, because the sum of the small lifts against the weights is small: the value of
the cubic form is real. The product of the amplitudes is close to one, because their squares have mean one.
-/

namespace Duplex.Law
open Finset Function ProperPlex Duplex.Dense Duplex.Transfer Duplex.Selection Duplex.Points
open scoped ComplexConjugate

noncomputable section

/-! ## Real inequalities -/

theorem sin_near {x : ℝ} (h : |x| ≤ 1) : |x - Real.sin x| ≤ |x| ^ 3 := by
  have key : ∀ x : ℝ, 0 < x → x ≤ 1 → |x - Real.sin x| ≤ x ^ 3 := fun x h0 h1 => by
    have h2 := Real.sin_lt h0
    have h3 := Real.sin_gt_sub_cube h0
    have h4 : 0 < x ^ 3 := by positivity
    rw [abs_of_pos (by linarith)]
    linarith
  rcases lt_trichotomy x 0 with h0 | rfl | h0
  · have h1 := key (-x) (by linarith) (by rwa [abs_of_neg h0] at h)
    rw [Real.sin_neg, neg_sub_neg, abs_sub_comm] at h1
    rwa [abs_of_neg h0]
  · simp
  · rw [abs_of_pos h0] at h ⊢
    exact key x h0 h

theorem prod_three_near {x : Fin 3 → ℝ} {κ : ℝ} (hκ : κ ≤ 1 / 100) (h : ∀ i, |x i - 1| ≤ κ) :
    |∏ i, x i - 1| ≤ 4 * κ ∧ (∏ i, x i - 1) ^ 2 ≤ 4 * ∑ i, (x i - 1) ^ 2 := by
  have h0 : 0 ≤ κ := (abs_nonneg _).trans (h 0)
  set a := x 0 - 1 with ha
  set b := x 1 - 1 with hb
  set c := x 2 - 1 with hc
  have e : ∏ i, x i - 1 = a + b + c + (a * b + b * c + a * c) + a * b * c := by
    rw [Fin.prod_univ_three, ha, hb, hc]
    ring
  have h1 : |∏ i, x i - 1| ≤ 1.1 * (|a| + |b| + |c|) := by
    rw [e]
    have h2 := abs_add_le (a + b + c + (a * b + b * c + a * c)) (a * b * c)
    have h3 := abs_add_le (a + b + c) (a * b + b * c + a * c)
    have h4 := abs_add_three a b c
    have h5 := abs_add_three (a * b) (b * c) (a * c)
    simp only [abs_mul] at h2 h5
    have a0 := abs_nonneg a
    have b0 := abs_nonneg b
    have c0 := abs_nonneg c
    have a1 : |a| ≤ 1 / 100 := (h 0).trans hκ
    have b1 : |b| ≤ 1 / 100 := (h 1).trans hκ
    have c1 : |c| ≤ 1 / 100 := (h 2).trans hκ
    have h6 : |a| * |b| ≤ 1 / 100 * |b| := mul_le_mul_of_nonneg_right a1 b0
    have h7 : |b| * |c| ≤ 1 / 100 * |c| := mul_le_mul_of_nonneg_right b1 c0
    have h8 : |a| * |c| ≤ 1 / 100 * |c| := mul_le_mul_of_nonneg_right a1 c0
    have h9 : |a| * |b| * |c| ≤ 1 * |c| / 100 := by
      have h10 : |a| * |b| ≤ 1 / 100 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h10 c0]
    linarith
  constructor
  · have := h 0
    have := h 1
    have := h 2
    linarith
  · have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    refine h2.trans ?_
    rw [Fin.sum_univ_three, ← sq_abs (x 0 - 1), ← sq_abs (x 1 - 1), ← sq_abs (x 2 - 1)]
    nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|b| - |c|), sq_nonneg (|a| - |c|), sq_nonneg |a|, sq_nonneg |b|, sq_nonneg |c|]

/-- Positive numbers whose squares have sum equal to their number. -/
theorem prod_near_one {ι : Type} [Fintype ι] {x : ι → ℝ} {V : ℝ} (h : ∀ i, |x i - 1| ≤ 1 / 2) (h1 : ∑ i, x i ^ 2 = Fintype.card ι)
    (hV : ∑ i, (x i - 1) ^ 2 ≤ V) : |∏ i, x i - 1| ≤ 3 * V := by
  have h2 : ∀ i, 1 / 2 ≤ x i := fun i => by linarith [(abs_le.mp (h i)).1]
  have h3 : ∑ i, (x i - 1) = -(∑ i, (x i - 1) ^ 2) / 2 := by
    have h4 : ∑ i, (x i - 1) ^ 2 = ∑ i, x i ^ 2 - 2 * ∑ i, (x i - 1) - Fintype.card ι := by
      have h5 : ∀ i, (x i - 1) ^ 2 = x i ^ 2 - 2 * (x i - 1) - 1 := fun i => by ring
      simp only [h5, sum_sub_distrib, ← mul_sum]
      simp
    rw [h4, h1]
    ring
  have h0 : 0 ≤ ∑ i, (x i - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : ∏ i, x i ≤ 1 := by
    have h5 : ∏ i, x i ≤ ∏ i, Real.exp (x i - 1) :=
      prod_le_prod₀ (fun i _ => by linarith [h2 i]) fun i _ => by linarith [Real.add_one_le_exp (x i - 1)]
    rw [← Real.exp_sum, h3] at h5
    exact h5.trans (Real.exp_le_one_iff.mpr (by linarith))
  have h5 : 1 - 3 * V ≤ ∏ i, x i := by
    have h6 : ∏ i, Real.exp ((x i - 1) - 2 * (x i - 1) ^ 2) ≤ ∏ i, x i := by
      refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
      have h7 : 0 < x i := by linarith [h2 i]
      rw [← Real.le_log_iff_exp_le h7]
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h7)
      have h8 : 1 - (x i)⁻¹ - ((x i - 1) - 2 * (x i - 1) ^ 2) = (x i - 1) ^ 2 * (2 * x i - 1) / x i := by
        field_simp
        ring
      have h9 : 0 ≤ (x i - 1) ^ 2 * (2 * x i - 1) / x i :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [h2 i])) h7.le
      linarith
    rw [← Real.exp_sum, sum_sub_distrib, ← mul_sum, h3] at h6
    have h7 := Real.add_one_le_exp (-(∑ i, (x i - 1) ^ 2) / 2 - 2 * ∑ i, (x i - 1) ^ 2)
    linarith
  rw [abs_le]
  constructor <;> linarith

theorem cauchy_weight {ι : Type} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (a b : ι → ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (h : (∑ i ∈ s, w i * a i ^ 2) * ∑ i ∈ s, w i * b i ^ 2 ≤ ω ^ 2) : ∑ i ∈ s, w i * (|a i| * |b i|) ≤ ω := by
  refine le_of_sq_le_sq (le_trans ?_ h) hω
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    fun i _ => ?_
  rw [← sq_abs (a i), ← sq_abs (b i)]
  ring

variable {n m : ℕ} {L : Square n} {T : Finset (Cell n)} {q : Cell n → ℝ}

theorem supported_of_sum (h0 : ∀ e, 0 ≤ q e) (hs : ∀ v, ∑ e with v ∈ latin L e, q e = cap L T v) : Supported L T q := fun e he v hv h => by
  have h1 := hs v
  rw [h, Nat.cast_zero] at h1
  exact he ((sum_eq_zero_iff_of_nonneg fun e _ => h0 e).mp h1 e (mem_filter.mpr ⟨mem_univ _, hv⟩))

/-- Sums over the cells of functions of the letters. -/
theorem sum_cells_eq (hs : ∀ v, ∑ e with v ∈ latin L e, q e = cap L T v) (x : Letter n → ℝ) :
    ∑ e, q e * cellSum (latin L) x e = ∑ v, cap L T v * x v := by
  have h1 : ∀ e, q e * cellSum (latin L) x e = ∑ v ∈ latin L e, q e * x v := fun e => by rw [cellSum, mul_sum]
  simp only [h1]
  rw [swap univ fun e v => q e * x v]
  exact sum_congr rfl fun v _ => by rw [← hs v, sum_mul]

namespace Lettering

variable (ℓ : Lettering L T m) {hm : 0 < m} {g J lam : ℝ} {u : Vect m} {Θ : Phase n} {y : Cell n → ℝ} {ξ : Letter n → ℝ}
  {κ κ₁ κ₂ κ₃ M V ω : ℝ}

/-- The amplitude of a letter. -/
def amp (hm : 0 < m) (u : Vect m) (v : Letter n) : ℝ := ‖u v.1 (ℓ.first hm v)‖

theorem amp_eq (hs : Stationary (ℓ.law q).weight u lam) (i : Fin 3) (a : Fin m) : ℓ.amp hm u (i, ℓ.letter i a) = ‖u i a‖ :=
  congrArg _ (ℓ.stationary_copy hm hs (ℓ.letter_rep hm i a))

theorem exists_copy {v : Letter n} (hv : cap L T v ≠ 0) : ∃ a, v = (v.1, ℓ.letter v.1 a) := by
  have h1 := ℓ.card v.1 v.2
  obtain ⟨a, ha⟩ := card_pos.mp (by rw [h1]; exact Nat.pos_of_ne_zero hv)
  exact ⟨a, Prod.ext rfl (mem_filter.mp ha).2.symm⟩

/-- The product of the values over a cell. -/
theorem prod_value (hs : Stationary (ℓ.law q).weight u lam) (e : Triple m) {c : Cell n} (hc : labels L c = ℓ.vals e) :
    ∏ i, u i (e i) = wave (cellSum (latin L) (ℓ.phases hm u) c) * (∏ i, ℓ.amp hm u (i, labels L c i) : ℝ) := by
  rw [wave_cell, hc]
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [vals, ℓ.amp_eq hs]
  exact ℓ.value_eq hm hs i (e i)

theorem sum_phases (θ : Phase n) : ∑ i, ∑ a, θ (i, ℓ.letter i a) = ∑ v, cap L T v • θ v := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => ℓ.sum_copies i fun b => θ (i, b)

/-- The conclusion of this part, for one stationary point. -/
theorem coherent_of_split (h0 : ∀ e, 0 ≤ q e) (hq : ∀ v, ∑ e with v ∈ latin L e, q e = cap L T v)
    (hs : Stationary (ℓ.law q).weight u lam) (S : Split L T m q (ℓ.phases hm u) Θ y ξ κ₁ κ₂) (hκ : κ ≤ 1 / 100) (hκ₁ : κ₁ ≤ κ)
    (hA : ∀ i a, |‖u i a‖ - 1| ≤ κ ∧ |ξ (i, ℓ.letter i a)| ≤ κ) (hM : ∑ e, q e * ‖cellSum (latin L) (ℓ.phases hm u) e‖ ^ 2 ≤ M)
    (hV : ∑ i, ∑ a, (‖u i a‖ - 1) ^ 2 ≤ V) (hP : ‖((∑ e, q e * y e : ℝ) : UnitAddCircle) - ∑ v, cap L T v • Θ v‖ ≤ κ₃)
    (hω : 0 ≤ ω) (hVM : 4 * V * M ≤ ω ^ 2) :
    ‖(∏ i, ∏ a, conj (u i a)) - 1‖ ≤ 3 * V + 8 * (κ₃ + 160 * κ * M + ω) ∧
      ∀ e, (ℓ.law q).weight e ≠ 0 → ‖(∏ i, u i (e i)) - 1‖ ≤ 36 * κ := by
  set θ := ℓ.phases hm u with hθ
  set A := ℓ.amp hm u with hAd
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsup := supported_of_sum h0 hq
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hA 0 ⟨0, hm⟩).1
  have hA' : ∀ v, cap L T v ≠ 0 → |A v - 1| ≤ κ ∧ |ξ v| ≤ κ := fun v hv => by
    obtain ⟨a, ha⟩ := ℓ.exists_copy hv
    rw [ha, hAd, ℓ.amp_eq hs]
    exact hA _ a
  have hne : ∀ c, q c ≠ 0 → ∀ i, cap L T (i, labels L c i) ≠ 0 := fun c hc i => hsup c hc _ (label_mem i c)
  -- the lifts of the phases
  let t (c : Cell n) : ℝ := y c + cellSum (latin L) ξ c
  have ht1 : ∀ c, q c ≠ 0 → (t c : UnitAddCircle) = cellSum (latin L) θ c := fun c hc => by
    simp only [t]
    rw [AddCircle.coe_add, S.lift c hc, coe_cell, cell_total, cell_total, cell_total, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (S.split _ (hne c hc i)).symm
  have ht2 : ∀ c, q c ≠ 0 → |t c| ≤ 4 * κ := fun c hc => by
    have h1 : |cellSum (latin L) ξ c| ≤ 3 * κ := by
      rw [cell_total]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (hA' _ (hne c hc i)).2).trans_eq ?_)
      simp
    linarith [abs_add_le (y c) (cellSum (latin L) ξ c), S.small c hc]
  have ht3 : ∑ c, q c * t c ^ 2 ≤ M := by
    refine le_trans (sum_le_sum fun c _ => ?_) hM
    by_cases hc : q c = 0
    · simp [hc]
    · rw [← ht1 c hc, norm_coe_eq (by linarith [ht2 c hc]), sq_abs]
  -- the amplitudes of the cells
  let B (c : Cell n) : ℝ := ∏ i, A (i, labels L c i)
  have hB : ∀ c, q c ≠ 0 → |B c - 1| ≤ 4 * κ ∧ (B c - 1) ^ 2 ≤ 4 * ∑ i, (A (i, labels L c i) - 1) ^ 2 := fun c hc =>
    prod_three_near hκ fun i => (hA' _ (hne c hc i)).1
  have hB2 : ∑ c, q c * (B c - 1) ^ 2 ≤ 4 * V := by
    have h1 : ∑ c, q c * (B c - 1) ^ 2 ≤ ∑ c, 4 * (q c * cellSum (latin L) (fun v => (A v - 1) ^ 2) c) := sum_le_sum fun c _ => by
      by_cases hc : q c = 0
      · simp [hc]
      · rw [cell_total]
        have := mul_le_mul_of_nonneg_left (hB c hc).2 (h0 c)
        refine this.trans_eq ?_
        rw [mul_left_comm]
        rfl
    refine h1.trans ?_
    rw [← mul_sum, sum_cells_eq hq]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hV) (by norm_num)
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have h2 := ℓ.sum_copies i fun b => (A (i, b) - 1) ^ 2
    simp only [nsmul_eq_mul] at h2
    rw [← h2]
    exact sum_congr rfl fun a _ => by rw [hAd, ℓ.amp_eq hs]
  -- the value is real
  have hval : ∑ c, q c * (B c * Real.sin (2 * Real.pi * t c)) = 0 := by
    have h1 := stationary_value hm hs
    have h2 : cubic (ℓ.law q).weight u = (∑ c, (q c : ℂ) * (wave (cellSum (latin L) θ c) * (B c : ℂ))) / m := by
      have h3 := ℓ.sum_weight hm hsup fun x => ∏ i, (wave (θ (i, x i)) * (A (i, x i) : ℂ))
      rw [cubic]
      refine Eq.trans (sum_congr rfl fun e _ => ?_) (h3.trans ?_)
      · congr 1
        refine prod_congr rfl fun i _ => ?_
        rw [vals, hAd, ℓ.amp_eq hs]
        exact ℓ.value_eq hm hs i (e i)
      · congr 1
        refine sum_congr rfl fun c _ => ?_
        rw [prod_mul_distrib, wave_cell]
        simp only [B]
        push_cast
        rfl
    rw [h1, eq_div_iff (by exact_mod_cast hm.ne')] at h2
    have h3 := congrArg Complex.im h2
    rw [Complex.im_sum] at h3
    have h4 : ((lam : ℂ) * (m : ℂ)).im = 0 := by simp
    rw [h4] at h3
    rw [h3]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : q c = 0
    · simp [hc]
    · rw [← ht1 c hc, wave_coe, SteinerArithmetic.turn, mul_comm Complex.I, Complex.im_ofReal_mul, mul_comm (Complex.exp _),
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hsum : |∑ c, q c * t c| ≤ 160 * κ * M + ω := by
    have hpi := Real.pi_pos
    have hpi4 := Real.pi_lt_d2
    have h1 : 2 * Real.pi * ∑ c, q c * t c = ∑ c, q c * (2 * Real.pi * t c - B c * Real.sin (2 * Real.pi * t c)) := by
      simp only [mul_sub, sum_sub_distrib]
      rw [hval, sub_zero, mul_sum]
      exact sum_congr rfl fun c _ => by ring
    have h2 : ∀ c, |q c * (2 * Real.pi * t c - B c * Real.sin (2 * Real.pi * t c))| ≤
        2 * Real.pi * (160 * κ * (q c * t c ^ 2) + q c * (|B c - 1| * |t c|)) := fun c => by
      by_cases hc : q c = 0
      · simp [hc]
      have h3 := ht2 c hc
      set x := 2 * Real.pi * t c with hx
      have h4 : |x| = 2 * Real.pi * |t c| := by rw [hx, abs_mul, abs_of_pos (by positivity)]
      have h5 : |x| ≤ 1 := by
        rw [h4]
        nlinarith [abs_nonneg (t c)]
      have h6 := sin_near h5
      have h7 : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
      have h8 : x - B c * Real.sin x = (x - Real.sin x) - (B c - 1) * Real.sin x := by ring
      have h9 : |x - B c * Real.sin x| ≤ |x| ^ 3 + |B c - 1| * |x| := by
        rw [h8]
        refine (abs_sub _ _).trans (add_le_add h6 ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
      have h10 : |x| ^ 3 ≤ 2 * Real.pi * (160 * κ * t c ^ 2) := by
        have h11 : |x| ^ 3 = 2 * Real.pi * ((2 * Real.pi) ^ 2 * |t c| * t c ^ 2) := by
          rw [h4, ← sq_abs (t c)]
          ring
        rw [h11]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
        have h12 : (2 * Real.pi) ^ 2 ≤ 40 := by nlinarith
        calc (2 * Real.pi) ^ 2 * |t c| ≤ 40 * (4 * κ) := mul_le_mul h12 h3 (abs_nonneg _) (by norm_num)
          _ = 160 * κ := by ring
      rw [abs_mul, abs_of_nonneg (h0 c)]
      have h13 : |x| ^ 3 + |B c - 1| * |x| ≤ 2 * Real.pi * (160 * κ * t c ^ 2 + |B c - 1| * |t c|) := by
        rw [h4] at h10 ⊢
        linarith
      refine (mul_le_mul_of_nonneg_left (h9.trans h13) (h0 c)).trans_eq ?_
      ring
    have h3 : |2 * Real.pi * ∑ c, q c * t c| ≤ 2 * Real.pi * (160 * κ * M + ω) := by
      rw [h1]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => h2 c).trans ?_)
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht3 (by positivity)) ?_) (by positivity)
      refine cauchy_weight univ h0 (fun c => B c - 1) t hω ?_
      have h4 : 0 ≤ ∑ c, q c * t c ^ 2 := sum_nonneg fun c _ => mul_nonneg (h0 c) (sq_nonneg _)
      have h5 : 0 ≤ ∑ c, q c * (B c - 1) ^ 2 := sum_nonneg fun c _ => mul_nonneg (h0 c) (sq_nonneg _)
      exact (mul_le_mul hB2 ht3 h4 (h5.trans hB2)).trans hVM
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  -- the sum of all phases
  have hphase : ‖∑ v, cap L T v • θ v‖ ≤ κ₃ + 160 * κ * M + ω := by
    have h1 : ∑ v, cap L T v • θ v = ∑ v, cap L T v • Θ v + ((∑ v, cap L T v * ξ v : ℝ) : UnitAddCircle) := by
      rw [coe_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : cap L T v = 0
      · simp [hv]
      · rw [S.split v hv, smul_add]
        congr 1
        rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
    have h2 : ∑ c, q c * t c = ∑ c, q c * y c + ∑ v, cap L T v * ξ v := by
      rw [← sum_cells_eq hq, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by simp only [t]; ring
    have h3 : ∑ v, cap L T v • θ v = ((∑ c, q c * t c : ℝ) : UnitAddCircle) -
        (((∑ c, q c * y c : ℝ) : UnitAddCircle) - ∑ v, cap L T v • Θ v) := by
      rw [h1, h2, AddCircle.coe_add]
      abel
    rw [h3]
    have h4 := norm_coe_le (∑ c, q c * t c)
    linarith [norm_sub_le ((∑ c, q c * t c : ℝ) : UnitAddCircle) (((∑ c, q c * y c : ℝ) : UnitAddCircle) - ∑ v, cap L T v • Θ v)]
  constructor
  · have h1 : ∏ i, ∏ a, conj (u i a) = wave (-∑ v, cap L T v • θ v) * ((∏ p : Fin 3 × Fin m, ‖u p.1 p.2‖ : ℝ) : ℂ) := by
      rw [← ℓ.sum_phases, ← sum_neg_distrib, wave_sum, Fintype.prod_prod_type]
      push_cast
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib, wave_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun a _ => ?_
      nth_rw 1 [ℓ.value_eq hm hs i a]
      rw [map_mul, Complex.conj_ofReal, wave_neg]
    have h2 : |∏ p : Fin 3 × Fin m, ‖u p.1 p.2‖ - 1| ≤ 3 * V := by
      refine prod_near_one (fun p => (hA p.1 p.2).1.trans (by linarith)) ?_ ?_
      · rw [Fintype.sum_prod_type]
        simp only [hs.1 _]
        simp
      · rw [Fintype.sum_prod_type]
        exact hV
    set R := ∏ p : Fin 3 × Fin m, ‖u p.1 p.2‖
    set w := wave (-∑ v, cap L T v • θ v)
    have h3 : w * (R : ℂ) - 1 = w * ((R - 1 : ℝ) : ℂ) + (w - 1) := by
      push_cast
      ring
    rw [h1, h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 := wave_near (-∑ v, cap L T v • θ v)
    rw [norm_neg] at h4
    linarith
  · intro e he
    obtain ⟨c, hc, hqc⟩ := ℓ.exists_cell he
    rw [ℓ.prod_value hs e hc]
    change ‖wave (cellSum (latin L) θ c) * (B c : ℂ) - 1‖ ≤ _
    set w := wave (cellSum (latin L) θ c)
    have h3 : w * (B c : ℂ) - 1 = w * ((B c - 1 : ℝ) : ℂ) + (w - 1) := by
      push_cast
      ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 := wave_near (cellSum (latin L) θ c)
    have h5 : ‖cellSum (latin L) θ c‖ ≤ 4 * κ := by
      rw [← ht1 c hqc]
      exact (norm_coe_le _).trans (ht2 c hqc)
    linarith [(hB c hqc).1]

end Lettering

end

end Duplex.Law
