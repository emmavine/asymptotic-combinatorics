module

public import RuskeySavage.Selection.IntervalLaw

@[expose] public section

/-!
# The finite inequality behind one extension of an interval

`dv x y = x log (x / y) - x + y`. `step_ineq` says that, when a pair of positions is coupled by `kap`, the
weighted costs of the two ends do not decrease in mean once the weights are raised by `incL`, `incR`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- Cost of the pair of probabilities `(x, y)`. -/
noncomputable def dv (x y : ℝ) : ℝ := x * Real.log (x / y) - x + y

/-- `φ t = t log t - t + 1`. -/
noncomputable def phi (t : ℝ) : ℝ := t * Real.log t - t + 1

lemma mul_log_ge {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) : x - c ≤ x * Real.log (x / c) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp [hc.le]
  have := Real.one_sub_inv_le_log_of_pos (div_pos h hc)
  have h2 := mul_le_mul_of_nonneg_left this h.le
  rw [inv_div] at h2
  have : x * (1 - c / x) = x - c := by field_simp
  linarith

lemma dv_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y = 0 → x = 0) : 0 ≤ dv x y := by
  unfold dv
  rcases hy.eq_or_lt with hy0 | hy0
  · rw [h hy0.symm, ← hy0]; simp
  have := mul_log_ge hx hy0
  linarith

/-- Joint convexity of `dv` (log-sum inequality). -/
lemma dv_convex {ι : Type*} (s : Finset ι) (w u v : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) (hac : ∀ i ∈ s, v i = 0 → u i = 0) :
    dv (∑ i ∈ s, w i * u i) (∑ i ∈ s, w i * v i) ≤ ∑ i ∈ s, w i * dv (u i) (v i) := by
  set U := ∑ i ∈ s, w i * u i with hU
  set W := ∑ i ∈ s, w i * v i with hW
  have hU0 : 0 ≤ U := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hu i hi)
  have hW0 : 0 ≤ W := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hv i hi)
  rcases hW0.eq_or_lt with h0 | h0
  · have : U = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have := (sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hw i hi) (hv i hi)).1 h0.symm i hi
      rcases mul_eq_zero.1 this with h | h
      · rw [h, zero_mul]
      · rw [hac i hi h, mul_zero]
    rw [this, ← h0]
    have : dv 0 0 = 0 := by simp [dv]
    rw [this]
    exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (dv_nonneg (hu i hi) (hv i hi) (hac i hi))
  have key : ∀ i ∈ s, w i * (u i * Real.log (U / W) - v i * (U / W) + v i) ≤
      w i * dv (u i) (v i) := by
    intro i hi
    rcases (hw i hi).eq_or_lt with h | hwi
    · rw [← h]; simp
    refine mul_le_mul_of_nonneg_left ?_ hwi.le
    rcases (hu i hi).eq_or_lt with h | hui
    · have : 0 ≤ v i * (U / W) := mul_nonneg (hv i hi) (div_nonneg hU0 h0.le)
      unfold dv; rw [← h]; simp; linarith
    have hvi : 0 < v i := (hv i hi).lt_of_ne fun h => hui.ne' (hac i hi h.symm)
    have hUp : 0 < U := lt_of_lt_of_le (mul_pos hwi hui)
      (single_le_sum (f := fun i => w i * u i) (fun i hi => mul_nonneg (hw i hi) (hu i hi)) hi)
    have hr : 0 < U / W := div_pos hUp h0
    have h1 := mul_log_ge (hu i hi) (mul_pos hr hvi)
    have h2 : Real.log (u i / (U / W * v i)) = Real.log (u i / v i) - Real.log (U / W) := by
      rw [show u i / (U / W * v i) = u i / v i / (U / W) by rw [div_div, mul_comm],
        Real.log_div (div_pos hui hvi).ne' hr.ne']
    rw [h2, mul_sub] at h1
    unfold dv
    linarith [mul_comm (U / W) (v i)]
  refine le_trans (le_of_eq ?_) (sum_le_sum key)
  have e : ∑ i ∈ s, w i * (u i * Real.log (U / W) - v i * (U / W) + v i) =
      U * Real.log (U / W) - W * (U / W) + W := by
    rw [hU, hW, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← hU, ← hW]; ring
  rw [e, mul_div_cancel₀ _ h0.ne']
  rfl

/-- Loss when the second argument moves from `α` to `α'`. -/
lemma dv_shift {x α α' : ℝ} (hx : 0 ≤ x) (hα : 0 < α) (hα' : 0 ≤ α') (h : α' = 0 → x = 0) :
    dv x α - dv x α' ≤ (x / α - 1) * (α' - α) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]; unfold dv; simp
  have ha : 0 < α' := hα'.lt_of_ne fun e => h0.ne' (h e.symm)
  have h1 : Real.log (x / α) - Real.log (x / α') = Real.log (α' / α) := by
    rw [Real.log_div h0.ne' hα.ne', Real.log_div h0.ne' ha.ne', Real.log_div ha.ne' hα.ne']; ring
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hα)) h0.le
  have h3 : x * (α' / α - 1) + α - α' = (x / α - 1) * (α' - α) := by field_simp; ring
  have h4 : dv x α - dv x α' = x * Real.log (α' / α) + α - α' := by
    unfold dv; rw [← h1]; ring
  linarith

lemma phi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi t := by
  have := mul_log_ge ht one_pos
  rw [div_one] at this
  unfold phi; linarith

lemma phi_sq {t : ℝ} (ht : 0 ≤ t) (h2 : t ≤ 2) : (t - 1) ^ 2 ≤ 6 * phi t := by
  have key : (Real.sqrt t - 1) ^ 2 ≤ phi t := by
    rcases ht.eq_or_lt with h | h
    · rw [← h]; simp [phi]
    set s := Real.sqrt t with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 h
    have hsq : s ^ 2 = t := Real.sq_sqrt ht
    have h1 := Real.one_sub_inv_le_log_of_pos hs0
    have h3 : Real.log t = 2 * Real.log s := by rw [← hsq, Real.log_pow]; norm_num
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)
    have h5 : 2 * s ^ 2 * (1 - s⁻¹) = 2 * s ^ 2 - 2 * s := by field_simp
    unfold phi
    rw [h3, ← hsq]
    nlinarith [h4, h5]
  have hs : Real.sqrt t ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hs0 := Real.sqrt_nonneg t
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have h1 : (Real.sqrt t + 1) ^ 2 ≤ 25 / 4 := by nlinarith
  have h2 : (t - 1) ^ 2 = (Real.sqrt t - 1) ^ 2 * (Real.sqrt t + 1) ^ 2 := by
    linear_combination -(t - 1 + (Real.sqrt t ^ 2 - 1)) * hsq
  have h3 : (Real.sqrt t + 1) ^ 2 ≤ 6 := by
    have : Real.sqrt t ≤ 1415 / 1000 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
    nlinarith
  rw [h2, mul_comm (6 : ℝ)]
  exact mul_le_mul key h3 (sq_nonneg _) (le_trans (sq_nonneg _) key)

lemma phi_lin {t : ℝ} (h2 : 2 ≤ t) : t - 1 ≤ 4 * phi t := by
  have h1 := mul_log_ge (by linarith : (0 : ℝ) ≤ t) two_pos
  rw [Real.log_div (by linarith) two_ne_zero, mul_sub] at h1
  have h3 := Real.log_two_gt_d9
  have h4 : t * 0.69 ≤ t * Real.log 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    linarith
  unfold phi; linarith

lemma cross {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ≤ 2 ∨ v ≤ 2) :
    |u - 1| * |v - 1| ≤ 4 * (phi u + phi v) := by
  have pu := phi_nonneg hu
  have pv := phi_nonneg hv
  have big : ∀ u v : ℝ, 0 ≤ v → v ≤ 2 → 2 ≤ u → |u - 1| * |v - 1| ≤ 4 * (phi u + phi v) := by
    intro u v hv hv2 hu2
    have h1 : |v - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |u - 1| = u - 1 := abs_of_nonneg (by linarith)
    have h3 := phi_lin hu2
    have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (u - 1))
    have pv := phi_nonneg hv
    linarith
  by_cases h1 : u ≤ 2
  · by_cases h2 : v ≤ 2
    · have a := phi_sq hu h1
      have b := phi_sq hv h2
      have c := two_mul_le_add_sq |u - 1| |v - 1|
      rw [sq_abs, sq_abs] at c
      linarith
    · have := big v u hu h1 (le_of_lt (not_le.1 h2))
      linarith [mul_comm |u - 1| |v - 1|]
  · have h2 : v ≤ 2 := h.resolve_left h1
    exact big u v hv h2 (le_of_lt (not_le.1 h1))

/-- One of the four contributions of a forbidden pair. -/
lemma four_bound {c x y z : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy2 : y ≤ 2)
    (hz : 0 ≤ z) :
    c * ((x - 1) * (y - z)) ≤ 4 * (phi x + phi y) + 4 * (phi x + phi z) := by
  have h1 : (x - 1) * (y - 1) ≤ 4 * (phi x + phi y) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]; exact cross hx hy (Or.inr hy2)
  have h2 : -((x - 1) * (z - 1)) ≤ 4 * (phi x + phi z) := by
    by_cases h : x ≤ 2 ∨ z ≤ 2
    · refine le_trans (neg_le_abs _) ?_
      rw [abs_mul]; exact cross hx hz h
    · rw [not_or, not_le, not_le] at h
      have : 0 ≤ (x - 1) * (z - 1) := mul_nonneg (by linarith) (by linarith)
      have := phi_nonneg hx
      have := phi_nonneg hz
      linarith
  have h3 : (x - 1) * (y - z) ≤ 4 * (phi x + phi y) + 4 * (phi x + phi z) := by
    have : (x - 1) * (y - z) = (x - 1) * (y - 1) + -((x - 1) * (z - 1)) := by ring
    linarith
  have h4 : 0 ≤ 4 * (phi x + phi y) + 4 * (phi x + phi z) := by
    have := phi_nonneg hx
    have := phi_nonneg hy
    have := phi_nonneg hz
    linarith
  calc c * ((x - 1) * (y - z)) ≤ c * (4 * (phi x + phi y) + 4 * (phi x + phi z)) :=
        mul_le_mul_of_nonneg_left h3 hc
    _ ≤ 1 * (4 * (phi x + phi y) + 4 * (phi x + phi z)) := mul_le_mul_of_nonneg_right hc1 h4
    _ = _ := one_mul _

/-- Raise of the weight of the value `x` at the left end. -/
noncomputable def incL (α β : A → ℝ) (G : Finset (A × A)) (x : A) : ℝ :=
  if x = 0 then 32 * ∑ p ∈ G, α p.1 * β p.2 / α 0 else 32 * ∑ p ∈ G, if p.1 = x then β p.2 else 0

/-- Raise of the weight of the value `y` at the right end. -/
noncomputable def incR (α β : A → ℝ) (G : Finset (A × A)) (y : A) : ℝ :=
  if y = 0 then 32 * ∑ p ∈ G, α p.1 * β p.2 / β 0 else 32 * ∑ p ∈ G, if p.2 = y then α p.1 else 0

lemma incL_nonneg {α β : A → ℝ} (hα : ∀ x, 0 ≤ α x) (hβ : ∀ y, 0 ≤ β y) (G : Finset (A × A))
    (x : A) : 0 ≤ incL α β G x := by
  unfold incL
  split_ifs
  · exact mul_nonneg (by norm_num) (sum_nonneg fun p _ =>
      div_nonneg (mul_nonneg (hα _) (hβ _)) (hα _))
  · exact mul_nonneg (by norm_num) (sum_nonneg fun p _ => by
      split_ifs
      exacts [hβ _, le_rfl])

lemma incR_nonneg {α β : A → ℝ} (hα : ∀ x, 0 ≤ α x) (hβ : ∀ y, 0 ≤ β y) (G : Finset (A × A))
    (y : A) : 0 ≤ incR α β G y := by
  unfold incR
  split_ifs
  · exact mul_nonneg (by norm_num) (sum_nonneg fun p _ =>
      div_nonneg (mul_nonneg (hα _) (hβ _)) (hβ _))
  · exact mul_nonneg (by norm_num) (sum_nonneg fun p _ => by
      split_ifs
      exacts [hα _, le_rfl])

lemma sum_incL_mul {α β : A → ℝ} {G : Finset (A × A)} (hG : ∀ p ∈ G, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (h0 : G.Nonempty → α 0 ≠ 0) (f : A → ℝ) :
    ∑ x, incL α β G x * (α x * f x) = ∑ p ∈ G, 32 * (α p.1 * β p.2) * (f p.1 + f 0) := by
  have split : ∀ x, incL α β G x * (α x * f x) =
      (∑ p ∈ G, if x = p.1 then 32 * (α p.1 * β p.2) * f p.1 else 0) +
      (∑ p ∈ G, if x = 0 then 32 * (α p.1 * β p.2) * f 0 else 0) := by
    intro x
    unfold incL
    by_cases hx : x = 0
    · subst hx
      have h1 : ∑ p ∈ G, (if (0 : A) = p.1 then 32 * (α p.1 * β p.2) * f p.1 else 0) = 0 :=
        sum_eq_zero fun p hp => if_neg (hG p hp).1.symm
      rw [if_pos rfl, h1, zero_add, mul_sum, sum_mul]
      refine sum_congr rfl fun p hp => ?_
      have := h0 ⟨p, hp⟩
      rw [if_pos rfl]; field_simp
    · rw [if_neg hx]
      have h1 : ∑ p ∈ G, (if x = 0 then 32 * (α p.1 * β p.2) * f 0 else 0) = 0 :=
        sum_eq_zero fun p _ => if_neg hx
      rw [h1, add_zero, mul_sum, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p.1 = x
      · rw [if_pos h, if_pos h.symm, h]; ring
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
  simp_rw [split]
  rw [sum_add_distrib, sum_comm]
  conv_lhs => arg 2; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ite_eq' univ p.1, sum_ite_eq' univ (0 : A), if_pos (mem_univ _), if_pos (mem_univ _)]
  ring

lemma sum_incR_mul {α β : A → ℝ} {G : Finset (A × A)} (hG : ∀ p ∈ G, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (h0 : G.Nonempty → β 0 ≠ 0) (f : A → ℝ) :
    ∑ y, incR α β G y * (β y * f y) = ∑ p ∈ G, 32 * (α p.1 * β p.2) * (f p.2 + f 0) := by
  have split : ∀ y, incR α β G y * (β y * f y) =
      (∑ p ∈ G, if y = p.2 then 32 * (α p.1 * β p.2) * f p.2 else 0) +
      (∑ p ∈ G, if y = 0 then 32 * (α p.1 * β p.2) * f 0 else 0) := by
    intro y
    unfold incR
    by_cases hy : y = 0
    · subst hy
      have h1 : ∑ p ∈ G, (if (0 : A) = p.2 then 32 * (α p.1 * β p.2) * f p.2 else 0) = 0 :=
        sum_eq_zero fun p hp => if_neg (hG p hp).2.symm
      rw [if_pos rfl, h1, zero_add, mul_sum, sum_mul]
      refine sum_congr rfl fun p hp => ?_
      have := h0 ⟨p, hp⟩
      rw [if_pos rfl]; field_simp
    · rw [if_neg hy]
      have h1 : ∑ p ∈ G, (if y = 0 then 32 * (α p.1 * β p.2) * f 0 else 0) = 0 :=
        sum_eq_zero fun p _ => if_neg hy
      rw [h1, add_zero, mul_sum, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p.2 = y
      · rw [if_pos h, if_pos h.symm, h]; ring
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
  simp_rw [split]
  rw [sum_add_distrib, sum_comm]
  conv_lhs => arg 2; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ite_eq' univ p.2, sum_ite_eq' univ (0 : A), if_pos (mem_univ _), if_pos (mem_univ _)]
  ring

/-- Data of one extension: laws before (`α`, `β` under the law, `a`, `b` under the tested measure), the
joint tested law `P` and the joint law `kap α β G`. -/
structure Ext (α β a b : A → ℝ) (P : A → A → ℝ) (G : Finset (A × A)) : Prop where
  α0 : ∀ x, 0 ≤ α x
  β0 : ∀ y, 0 ≤ β y
  αs : ∑ x, α x = 1
  βs : ∑ y, β y = 1
  P0 : ∀ x y, 0 ≤ P x y
  Pa : ∀ x, ∑ y, P x y = a x
  Pb : ∀ y, ∑ x, P x y = b y
  K0 : ∀ x y, 0 ≤ kap α β G x y
  ac : ∀ x y, kap α β G x y = 0 → P x y = 0
  nz : ∀ p ∈ G, p.1 ≠ 0 ∧ p.2 ≠ 0
  half : G.Nonempty → 1 / 2 ≤ α 0 ∧ 1 / 2 ≤ β 0
  as1 : ∑ x, a x = 1
  bs1 : ∑ y, b y = 1

/-- The mean cost after the extension dominates the cost before, minus the loss of the left end. -/
lemma left_end {α β a b : A → ℝ} {P : A → A → ℝ} {G : Finset (A × A)} (E : Ext α β a b P G)
    (W : A → ℝ) (hW : ∀ x, 0 ≤ W x) :
    ∑ x, W x * dv (a x) (α x) -
        ∑ p ∈ G, α p.1 * β p.2 * (b 0 / β 0 - b p.2 / β p.2) *
          (W p.1 * (a p.1 / α p.1 - 1) - W 0 * (a 0 / α 0 - 1)) ≤
      ∑ y, b y * ∑ x, W x * dv (P x y / b y) (kap α β G x y / β y) := by
  have a0 : ∀ x, 0 ≤ a x := fun x => E.Pa x ▸ sum_nonneg fun y _ => E.P0 x y
  have b0 : ∀ y, 0 ≤ b y := fun y => E.Pb y ▸ sum_nonneg fun x _ => E.P0 x y
  have Kx : ∀ x, ∑ y, kap α β G x y = α x := fun x => sum_kap_right E.βs G x
  have Ky : ∀ y, ∑ x, kap α β G x y = β y := fun y => sum_kap_left E.αs G y
  have Pb0 : ∀ x y, b y = 0 → P x y = 0 := fun x y h => by
    have := E.Pb y
    rw [h] at this
    exact (sum_eq_zero_iff_of_nonneg fun x _ => E.P0 x y).1 this x (mem_univ _)
  have bβ : ∀ y, β y = 0 → b y = 0 := fun y h => by
    rw [← E.Pb y]
    refine sum_eq_zero fun x _ => E.ac x y ?_
    have := Ky y
    rw [h] at this
    exact (sum_eq_zero_iff_of_nonneg fun x _ => E.K0 x y).1 this x (mem_univ _)
  have aα : ∀ x, α x = 0 → a x = 0 := fun x h => by
    rw [← E.Pa x]
    refine sum_eq_zero fun y _ => E.ac x y ?_
    have := Kx x
    rw [h] at this
    exact (sum_eq_zero_iff_of_nonneg fun y _ => E.K0 x y).1 this y (mem_univ _)
  set α' : A → ℝ := fun x => ∑ y, b y * (kap α β G x y / β y) with hα'
  have α'0 : ∀ x, 0 ≤ α' x := fun x =>
    sum_nonneg fun y _ => mul_nonneg (b0 y) (div_nonneg (E.K0 _ _) (E.β0 _))
  -- convexity
  have conv : ∀ x, dv (a x) (α' x) ≤ ∑ y, b y * dv (P x y / b y) (kap α β G x y / β y) := by
    intro x
    have e : ∑ y, b y * (P x y / b y) = a x := by
      rw [← E.Pa x]
      refine sum_congr rfl fun y _ => ?_
      rcases eq_or_ne (b y) 0 with h | h
      · rw [h, zero_mul, Pb0 x y h]
      · field_simp
    rw [← e]
    refine dv_convex univ b _ _ (fun y _ => b0 y) (fun y _ => div_nonneg (E.P0 _ _) (b0 _))
      (fun y _ => div_nonneg (E.K0 _ _) (E.β0 _)) fun y _ h => ?_
    rcases div_eq_zero_iff.1 h with h | h
    · rw [E.ac x y h, zero_div]
    · rw [bβ y h, div_zero]
  -- the displacement of the second argument
  have disp : ∀ x, α' x - α x = ∑ p ∈ G, α p.1 * β p.2 * (ind x p.1 - ind x 0) *
      (b 0 / β 0 - b p.2 / β p.2) := by
    intro x
    have e1 : α' x = ∑ y, (b y / β y) * (α x * β y) -
        ∑ p ∈ G, α p.1 * β p.2 * (ind x p.1 - ind x 0) *
          ∑ y, (b y / β y) * (ind y p.2 - ind y 0) := by
      simp only [hα']
      have : ∀ y, b y * (kap α β G x y / β y) = (b y / β y) * (α x * β y) -
          ∑ p ∈ G, α p.1 * β p.2 * (ind x p.1 - ind x 0) * ((b y / β y) * (ind y p.2 - ind y 0)) := by
        intro y
        rw [show b y * (kap α β G x y / β y) = (b y / β y) * kap α β G x y by ring, kap, mul_sub,
          mul_sum]
        congr 1
        exact sum_congr rfl fun p _ => by ring
      simp_rw [this]
      rw [sum_sub_distrib, sum_comm (t := G)]
      congr 1
      exact sum_congr rfl fun p _ => (mul_sum _ _ _).symm
    have e2 : ∑ y, (b y / β y) * (α x * β y) = α x := by
      have : ∀ y, (b y / β y) * (α x * β y) = α x * b y := by
        intro y
        rcases eq_or_ne (β y) 0 with h | h
        · rw [h, bβ y h]; simp
        · field_simp
      simp_rw [this]
      rw [← mul_sum, E.bs1, mul_one]
    have e3 : ∀ z : A, ∑ y, (b y / β y) * (ind y z - ind y 0) = b z / β z - b 0 / β 0 := by
      intro z
      simp [ind, mul_sub, sum_sub_distrib]
    rw [e1, e2]
    simp_rw [e3]
    rw [sub_sub_cancel_left, ← sum_neg_distrib]
    exact sum_congr rfl fun p _ => by ring
  have shift : ∀ x, dv (a x) (α x) - (a x / α x - 1) * (α' x - α x) ≤ dv (a x) (α' x) := by
    intro x
    rcases (E.α0 x).eq_or_lt with h | h
    · have h1 : α' x = 0 := by
        refine sum_eq_zero fun y _ => ?_
        have := Kx x
        rw [← h] at this
        rw [(sum_eq_zero_iff_of_nonneg fun y _ => E.K0 x y).1 this y (mem_univ _)]
        simp
      rw [h1, ← h]; simp
    have := dv_shift (x := a x) (α := α x) (α' := α' x) (a0 x) h (α'0 x) fun h0 => by
      rw [← E.Pa x]
      refine sum_eq_zero fun y _ => ?_
      have := (sum_eq_zero_iff_of_nonneg fun y _ =>
        mul_nonneg (b0 y) (div_nonneg (E.K0 _ _) (E.β0 _))).1 h0 y (mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact Pb0 x y h
      rcases div_eq_zero_iff.1 h with h | h
      · exact E.ac x y h
      · exact Pb0 x y (bβ y h)
    linarith
  have main : ∑ x, W x * (dv (a x) (α x) - (a x / α x - 1) * (α' x - α x)) ≤
      ∑ y, b y * ∑ x, W x * dv (P x y / b y) (kap α β G x y / β y) := by
    have : ∑ y, b y * ∑ x, W x * dv (P x y / b y) (kap α β G x y / β y) =
        ∑ x, W x * ∑ y, b y * dv (P x y / b y) (kap α β G x y / β y) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [this]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ((shift x).trans (conv x)) (hW x)
  refine le_trans (le_of_eq ?_) main
  have : ∑ x, W x * ((a x / α x - 1) * (α' x - α x)) =
      ∑ p ∈ G, α p.1 * β p.2 * (b 0 / β 0 - b p.2 / β p.2) *
        (W p.1 * (a p.1 / α p.1 - 1) - W 0 * (a 0 / α 0 - 1)) := by
    simp_rw [disp, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    have : ∀ x, W x * ((a x / α x - 1) * (α p.1 * β p.2 * (ind x p.1 - ind x 0) *
        (b 0 / β 0 - b p.2 / β p.2))) = α p.1 * β p.2 * (b 0 / β 0 - b p.2 / β p.2) *
          (W x * (a x / α x - 1) * ind x p.1 - W x * (a x / α x - 1) * ind x 0) :=
      fun x => by ring
    simp_rw [this]
    rw [← mul_sum, sum_sub_distrib]
    simp [ind]
  rw [← this, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma ext_swap {α β a b : A → ℝ} {P : A → A → ℝ} {G : Finset (A × A)} (E : Ext α β a b P G) :
    Ext β α b a (fun y x => P x y) (G.map (Equiv.prodComm A A).toEmbedding) ∧
      ∀ y x, kap β α (G.map (Equiv.prodComm A A).toEmbedding) y x = kap α β G x y := by
  have hk : ∀ y x, kap β α (G.map (Equiv.prodComm A A).toEmbedding) y x = kap α β G x y := by
    intro y x
    unfold kap
    rw [sum_map, mul_comm]
    congr 1
    exact sum_congr rfl fun p _ => by
      simp only [Equiv.toEmbedding_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      ring
  refine ⟨⟨E.β0, E.α0, E.βs, E.αs, fun y x => E.P0 x y, E.Pb, E.Pa,
    fun y x => hk y x ▸ E.K0 x y, fun y x h => E.ac x y (hk y x ▸ h), fun p hp => ?_,
    fun h => ?_, E.bs1, E.as1⟩, hk⟩
  · obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    exact (E.nz q hq).symm
  · rw [map_nonempty] at h
    exact (E.half h).symm

/-- **Compensation.** The weighted costs of the two ends do not decrease in mean. -/
lemma step_ineq {α β a b : A → ℝ} {P : A → A → ℝ} {G : Finset (A × A)} (E : Ext α β a b P G)
    (W V : A → ℝ) (hW : ∀ x, 0 ≤ W x) (hV : ∀ y, 0 ≤ V y)
    (hW1 : ∀ x, W x + incL α β G x ≤ 1) (hV1 : ∀ y, V y + incR α β G y ≤ 1) :
    (∑ x, W x * dv (a x) (α x)) + (∑ y, V y * dv (b y) (β y)) ≤
      (∑ y, b y * ∑ x, (W x + incL α β G x) * dv (P x y / b y) (kap α β G x y / β y)) +
        ∑ x, a x * ∑ y, (V y + incR α β G y) * dv (P x y / a x) (kap α β G x y / α x) := by
  have a0 : ∀ x, 0 ≤ a x := fun x => E.Pa x ▸ sum_nonneg fun y _ => E.P0 x y
  have b0 : ∀ y, 0 ≤ b y := fun y => E.Pb y ▸ sum_nonneg fun x _ => E.P0 x y
  have aα : ∀ x, α x = 0 → a x = 0 := fun x h => by
    rw [← E.Pa x]
    refine sum_eq_zero fun y _ => E.ac x y ?_
    have := sum_kap_right (α := α) E.βs G x
    rw [h] at this
    exact (sum_eq_zero_iff_of_nonneg fun y _ => E.K0 x y).1 this y (mem_univ _)
  have bβ : ∀ y, β y = 0 → b y = 0 := fun y h => by
    rw [← E.Pb y]
    refine sum_eq_zero fun x _ => E.ac x y ?_
    have := sum_kap_left (β := β) E.αs G y
    rw [h] at this
    exact (sum_eq_zero_iff_of_nonneg fun x _ => E.K0 x y).1 this x (mem_univ _)
  set W' := fun x => W x + incL α β G x with hW'
  set V' := fun y => V y + incR α β G y with hV'
  have W'0 : ∀ x, 0 ≤ W' x := fun x => add_nonneg (hW x) (incL_nonneg E.α0 E.β0 G x)
  have V'0 : ∀ y, 0 ≤ V' y := fun y => add_nonneg (hV y) (incR_nonneg E.α0 E.β0 G y)
  have L := left_end E W' W'0
  obtain ⟨E', hk⟩ := ext_swap E
  have R := left_end E' V' V'0
  simp only [hk, sum_map, Equiv.toEmbedding_apply, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap] at R
  -- the raises pay the losses
  have dphi : ∀ (α a : ℝ), (α = 0 → a = 0) → dv a α = α * phi (a / α) := by
    intro α a h
    unfold dv phi
    rcases eq_or_ne α 0 with h0 | h0
    · rw [h h0, h0]; simp
    · field_simp
  have incW : ∑ x, incL α β G x * dv (a x) (α x) =
      ∑ p ∈ G, 32 * (α p.1 * β p.2) * (phi (a p.1 / α p.1) + phi (a 0 / α 0)) := by
    rw [← sum_incL_mul E.nz (fun h => (lt_of_lt_of_le (by norm_num) (E.half h).1).ne')
      (fun x => phi (a x / α x))]
    exact sum_congr rfl fun x _ => by rw [dphi _ _ (aα x)]
  have incV : ∑ y, incR α β G y * dv (b y) (β y) =
      ∑ p ∈ G, 32 * (α p.1 * β p.2) * (phi (b p.2 / β p.2) + phi (b 0 / β 0)) := by
    rw [← sum_incR_mul E.nz (fun h => (lt_of_lt_of_le (by norm_num) (E.half h).2).ne')
      (fun y => phi (b y / β y))]
    exact sum_congr rfl fun y _ => by rw [dphi _ _ (bβ y)]
  have pay : ∑ p ∈ G, α p.1 * β p.2 * (b 0 / β 0 - b p.2 / β p.2) *
          (W' p.1 * (a p.1 / α p.1 - 1) - W' 0 * (a 0 / α 0 - 1)) +
        ∑ p ∈ G, β p.2 * α p.1 * (a 0 / α 0 - a p.1 / α p.1) *
          (V' p.2 * (b p.2 / β p.2 - 1) - V' 0 * (b 0 / β 0 - 1)) ≤
      (∑ x, incL α β G x * dv (a x) (α x)) + ∑ y, incR α β G y * dv (b y) (β y) := by
    rw [incW, incV, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hα, hβ⟩ := E.half ⟨p, hp⟩
    have x1 : 0 ≤ a p.1 / α p.1 := div_nonneg (a0 _) (E.α0 _)
    have y2 : 0 ≤ b p.2 / β p.2 := div_nonneg (b0 _) (E.β0 _)
    have x0 : 0 ≤ a 0 / α 0 := div_nonneg (a0 _) (E.α0 _)
    have y0 : 0 ≤ b 0 / β 0 := div_nonneg (b0 _) (E.β0 _)
    have x02 : a 0 / α 0 ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : a 0 ≤ 1 := E.as1 ▸ single_le_sum (fun x _ => a0 x) (mem_univ 0)
      linarith
    have y02 : b 0 / β 0 ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : b 0 ≤ 1 := E.bs1 ▸ single_le_sum (fun x _ => b0 x) (mem_univ 0)
      linarith
    have t1 := four_bound (W'0 p.1) (hW1 p.1) x1 y0 y02 y2
    have t2 := four_bound (W'0 0) (hW1 0) x0 y2 (z := b 0 / β 0)
    have t3 := four_bound (V'0 p.2) (hV1 p.2) y2 x0 x02 x1
    have t4 := four_bound (V'0 0) (hV1 0) y0 x1 (z := a 0 / α 0)
    have s2 : W' 0 * ((a 0 / α 0 - 1) * (b p.2 / β p.2 - b 0 / β 0)) ≤
        4 * (phi (a 0 / α 0) + phi (b p.2 / β p.2)) + 4 * (phi (a 0 / α 0) + phi (b 0 / β 0)) := by
      have := four_bound (c := W' 0) (x := b p.2 / β p.2) (y := a 0 / α 0) (z := 1) (W'0 0) (hW1 0)
        y2 x0 x02 zero_le_one
      have c := cross x0 y2 (Or.inl x02)
      have c' := cross x0 y0 (Or.inl x02)
      have h1 : (a 0 / α 0 - 1) * (b p.2 / β p.2 - b 0 / β 0) ≤
          4 * (phi (a 0 / α 0) + phi (b p.2 / β p.2)) +
            4 * (phi (a 0 / α 0) + phi (b 0 / β 0)) := by
        have e : (a 0 / α 0 - 1) * (b p.2 / β p.2 - b 0 / β 0) =
            (a 0 / α 0 - 1) * (b p.2 / β p.2 - 1) + -((a 0 / α 0 - 1) * (b 0 / β 0 - 1)) := by ring
        rw [e]
        refine add_le_add (le_trans (le_abs_self _) ?_) (le_trans (neg_le_abs _) ?_)
        · rw [abs_mul]; exact c
        · rw [abs_mul]; exact c'
      have nn : 0 ≤ 4 * (phi (a 0 / α 0) + phi (b p.2 / β p.2)) +
          4 * (phi (a 0 / α 0) + phi (b 0 / β 0)) := by
        have := phi_nonneg x0; have := phi_nonneg y2; have := phi_nonneg y0; linarith
      exact (mul_le_mul_of_nonneg_left h1 (W'0 0)).trans (mul_le_of_le_one_left nn (hW1 0))
    have s4 : V' 0 * ((b 0 / β 0 - 1) * (a p.1 / α p.1 - a 0 / α 0)) ≤
        4 * (phi (b 0 / β 0) + phi (a p.1 / α p.1)) + 4 * (phi (b 0 / β 0) + phi (a 0 / α 0)) := by
      have c := cross y0 x1 (Or.inl y02)
      have c' := cross y0 x0 (Or.inl y02)
      have h1 : (b 0 / β 0 - 1) * (a p.1 / α p.1 - a 0 / α 0) ≤
          4 * (phi (b 0 / β 0) + phi (a p.1 / α p.1)) +
            4 * (phi (b 0 / β 0) + phi (a 0 / α 0)) := by
        have e : (b 0 / β 0 - 1) * (a p.1 / α p.1 - a 0 / α 0) =
            (b 0 / β 0 - 1) * (a p.1 / α p.1 - 1) + -((b 0 / β 0 - 1) * (a 0 / α 0 - 1)) := by ring
        rw [e]
        refine add_le_add (le_trans (le_abs_self _) ?_) (le_trans (neg_le_abs _) ?_)
        · rw [abs_mul]; exact c
        · rw [abs_mul]; exact c'
      have nn : 0 ≤ 4 * (phi (b 0 / β 0) + phi (a p.1 / α p.1)) +
          4 * (phi (b 0 / β 0) + phi (a 0 / α 0)) := by
        have := phi_nonneg x0; have := phi_nonneg x1; have := phi_nonneg y0; linarith
      exact (mul_le_mul_of_nonneg_left h1 (V'0 0)).trans (mul_le_of_le_one_left nn (hV1 0))
    have total : W' p.1 * ((a p.1 / α p.1 - 1) * (b 0 / β 0 - b p.2 / β p.2)) +
        W' 0 * ((a 0 / α 0 - 1) * (b p.2 / β p.2 - b 0 / β 0)) +
        V' p.2 * ((b p.2 / β p.2 - 1) * (a 0 / α 0 - a p.1 / α p.1)) +
        V' 0 * ((b 0 / β 0 - 1) * (a p.1 / α p.1 - a 0 / α 0)) ≤
        32 * (phi (a p.1 / α p.1) + phi (a 0 / α 0)) +
          32 * (phi (b p.2 / β p.2) + phi (b 0 / β 0)) := by
      have := phi_nonneg x0; have := phi_nonneg x1
      have := phi_nonneg y0; have := phi_nonneg y2
      linarith
    have m0 : 0 ≤ α p.1 * β p.2 := mul_nonneg (E.α0 _) (E.β0 _)
    have := mul_le_mul_of_nonneg_left total m0
    linear_combination this
  have sW : ∑ x, W' x * dv (a x) (α x) =
      ∑ x, W x * dv (a x) (α x) + ∑ x, incL α β G x * dv (a x) (α x) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by simp only [hW']; ring
  have sV : ∑ y, V' y * dv (b y) (β y) =
      ∑ y, V y * dv (b y) (β y) + ∑ y, incR α β G y * dv (b y) (β y) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by simp only [hV']; ring
  linarith

end Combined.Draw
