module

public import MultiIndex.ExpLaw

/-!
# The lower bound `n^{k-2} C ≥ e^{k-2} + 1/4`

A first moment restricted to the typical event `∑ g(w e) ≤ n (1 + ε)`, with
`g x = β exp (-β N x)`, `N = n^d`, `d = k - 1` and `β = e^{-(d-1)}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace MultiIndex

/-! ## Factorials -/

lemma log_factorial_le (m : ℕ) :
    Real.log m.factorial ≤ m * Real.log m - m + Real.log (m + 1) + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have key : ∀ m : ℕ, 1 ≤ m →
      Real.log m.factorial ≤ m * Real.log m - m + Real.log m + 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm0 : (0:ℝ) < m := by exact_mod_cast hm
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have h : 1 / ((m:ℝ) + 1) ≤ Real.log (m + 1) - Real.log m := by
        have := Real.one_sub_inv_le_log_of_pos (x := ((m:ℝ) + 1) / m) (by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at this
        refine le_trans (le_of_eq ?_) this
        field_simp; ring
      have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ m + 1)
      rw [mul_one_div_cancel (by positivity)] at h2
      push_cast
      nlinarith
  have h1 := key m hm
  have h2 : Real.log m ≤ Real.log (m + 1) :=
    Real.log_le_log (by exact_mod_cast hm) (by linarith)
  linarith

lemma le_log_factorial (m : ℕ) : m * Real.log m - m ≤ Real.log m.factorial := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h := Stirling.le_log_factorial_stirling hm.ne'
  have h1 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

/-! ## The exponent is negative -/

/-- `∫ exp (-β x - g x)` up to the factor `1 / β`, truncated series. -/
noncomputable def Dp (β : ℝ) : ℝ := 1 - β / 2 + β ^ 2 / 6 - β ^ 3 / 24 + β ^ 4 / 120

/-- The other terms of the exponent. -/
noncomputable def Fp (β : ℝ) : ℝ := β / 2 - β ^ 2 / 18 + β ^ 3 / 96

lemma Dp_lt {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) : Dp β < Real.exp (-Fp β) := by
  have hF0 : 0 ≤ Fp β := by
    unfold Fp
    have : 0 ≤ β ^ 3 := by positivity
    nlinarith
  have hF1 : Fp β ≤ β / 2 := by
    unfold Fp
    have : β ^ 3 ≤ β ^ 2 * (1 / 2) := by nlinarith [sq_nonneg β]
    nlinarith [sq_nonneg β]
  have h := le_exp_neg hF0 (by linarith)
  refine lt_of_lt_of_le ?_ h
  have e : 1 - Fp β + Fp β ^ 2 / 2 - Fp β ^ 3 / 6 - Dp β
      = β ^ 2 * (1 / 72 - 5 * β / 288) + β ^ 4 * (139 / 25920 - 55 * β / 20736)
        + β ^ 6 * (1667 / 4478976 - 43 * β / 995328)
        + β ^ 8 * (1 / 331776 - β / 5308416) := by
    unfold Fp Dp; ring
  have p1 : 0 < β ^ 2 * (1 / 72 - 5 * β / 288) := by
    apply mul_pos (by positivity); linarith
  have p2 : 0 ≤ β ^ 4 * (139 / 25920 - 55 * β / 20736) := by
    apply mul_nonneg (by positivity); linarith
  have p3 : 0 ≤ β ^ 6 * (1667 / 4478976 - 43 * β / 995328) := by
    apply mul_nonneg (by positivity); linarith
  have p4 : 0 ≤ β ^ 8 * (1 / 331776 - β / 5308416) := by
    apply mul_nonneg (by positivity); linarith
  linarith

/-! ## One-variable integrals -/

lemma integrable_comb (m : ℕ) (c t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) :
    Integrable (fun x => ∑ j ∈ range m, c j * Real.exp (-(t j * x))) (expMeasure 1) :=
  integrable_finsetSum _ fun j _ => (integrable_exp_neg (ht j)).const_mul _

lemma integral_comb (m : ℕ) (c t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) :
    ∫ x, ∑ j ∈ range m, c j * Real.exp (-(t j * x)) ∂expMeasure 1
      = ∑ j ∈ range m, c j / (1 + t j) := by
  rw [integral_finsetSum _ fun j _ => (integrable_exp_neg (ht j)).const_mul _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_exp_neg (ht j), mul_one_div]

lemma inv_upper {a : ℝ} (ha : 0 < a) : 1 / (1 + a) ≤ 1 / a :=
  one_div_le_one_div_of_le ha (by linarith)

lemma inv_lower {a : ℝ} (ha : 0 < a) : 1 / a - (1 / a) ^ 2 ≤ 1 / (1 + a) := by
  rw [div_sub' ha.ne', div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  nlinarith

/-- The test function. -/
noncomputable def gt (β N x : ℝ) : ℝ := β * Real.exp (-(β * N * x))

lemma gt_nonneg {β : ℝ} (h0 : 0 < β) (N x : ℝ) : 0 ≤ gt β N x :=
  mul_nonneg h0.le (Real.exp_pos _).le

lemma gt_le {β N x : ℝ} (h0 : 0 < β) (hN : 0 < N) (hx : 0 ≤ x) : gt β N x ≤ β := by
  unfold gt
  have : Real.exp (-(β * N * x)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg (mul_pos h0 hN).le hx; linarith)
  nlinarith

lemma measurable_gt (β N : ℝ) : Measurable (gt β N) := by unfold gt; fun_prop

lemma integrable_bdd {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ}
    (h : ∀ x, 0 ≤ x → |f x| ≤ C) : Integrable f (expMeasure 1) :=
  Integrable.of_bound (C := C) hm.aestronglyMeasurable
    (exp_ae_nonneg.mono fun x hx => h x hx)

/-- `E exp (s g) ≤ exp ((s + s² / 2) / N)`. -/
lemma int_exp_pos {β N s : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (hN : 0 < N) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∫ x, Real.exp (s * gt β N x) ∂expMeasure 1 ≤ Real.exp ((s + s ^ 2 / 2) / N) := by
  have hbN : 0 < β * N := mul_pos h0 hN
  let c : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then s * β else (s * β) ^ 2
  let t : ℕ → ℝ := fun j => j * (β * N)
  have ht : ∀ j, 0 ≤ t j := fun j => by positivity
  have hle : ∫ x, Real.exp (s * gt β N x) ∂expMeasure 1
      ≤ ∫ x, ∑ j ∈ range 3, c j * Real.exp (-(t j * x)) ∂expMeasure 1 := by
    refine integral_mono_ae ?_ (integrable_comb 3 c t ht) ?_
    · refine integrable_bdd (C := Real.exp 1) (by have := measurable_gt β N; fun_prop) fun x hx => ?_
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have := gt_le h0 hN hx
      have := gt_nonneg h0 N x
      nlinarith
    · filter_upwards [exp_ae_nonneg] with x hx
      have hg1 := gt_le h0 hN hx
      have hg0 := gt_nonneg h0 N x
      have hb : |s * gt β N x| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hs.le hg0)]; nlinarith
      have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hb)).2
      refine (show _ ≤ 1 + s * gt β N x + (s * gt β N x) ^ 2 by linarith).trans (le_of_eq ?_)
      simp only [sum_range_succ, range_zero, sum_empty, c, t, gt]
      have e2 : Real.exp (-(2 * (β * N) * x)) = Real.exp (-(β * N * x)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      norm_num [e2]
      ring
  refine hle.trans ?_
  rw [integral_comb _ _ _ ht]
  refine le_trans ?_ (Real.add_one_le_exp _)
  simp only [sum_range_succ, range_zero, sum_empty, c, t]
  norm_num
  have u1 := inv_upper hbN
  have u2 := inv_upper (a := 2 * (β * N)) (by positivity)
  have v1 : s * β / (1 + β * N) ≤ s / N := by
    calc s * β / (1 + β * N) = s * β * (1 / (1 + β * N)) := by ring
      _ ≤ s * β * (1 / (β * N)) := mul_le_mul_of_nonneg_left u1 (by positivity)
      _ = s / N := by field_simp
  have v2 : (s * β) ^ 2 / (1 + 2 * (β * N)) ≤ s ^ 2 / 2 / N := by
    calc (s * β) ^ 2 / (1 + 2 * (β * N)) = (s * β) ^ 2 * (1 / (1 + 2 * (β * N))) := by ring
      _ ≤ (s * β) ^ 2 * (1 / (2 * (β * N))) := mul_le_mul_of_nonneg_left u2 (by positivity)
      _ = β * (s ^ 2 / 2 / N) := by field_simp
      _ ≤ 1 * (s ^ 2 / 2 / N) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := one_mul _
  rw [add_div]
  linarith

/-- `∫ (1 - exp (-g))` from below. -/
noncomputable def Pp (β : ℝ) : ℝ := 1 - β / 4 + β ^ 2 / 18 - β ^ 3 / 96

lemma exp_neg_gt {β N x : ℝ} (h0 : 0 < β) :
    Real.exp (-gt β N x) ≤ 1 - β * Real.exp (-(β * N * x)) + β ^ 2 / 2 * Real.exp (-(β * N * x)) ^ 2
      - β ^ 3 / 6 * Real.exp (-(β * N * x)) ^ 3 + β ^ 4 / 24 * Real.exp (-(β * N * x)) ^ 4 := by
  refine (exp_neg_le (gt_nonneg h0 N x)).trans (le_of_eq ?_)
  unfold gt; ring

/-- Cells outside the assignment. -/
lemma int_off {β N : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (hN : 0 < N) :
    ∫ x, Real.exp (-gt β N x) ∂expMeasure 1 ≤ Real.exp (-((Pp β - 2 / β / N) / N)) := by
  have hbN : 0 < β * N := mul_pos h0 hN
  let c : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then -β else if j = 2 then β ^ 2 / 2
    else if j = 3 then -(β ^ 3 / 6) else β ^ 4 / 24
  let t : ℕ → ℝ := fun j => j * (β * N)
  have ht : ∀ j, 0 ≤ t j := fun j => by positivity
  have hle : ∫ x, Real.exp (-gt β N x) ∂expMeasure 1
      ≤ ∫ x, ∑ j ∈ range 5, c j * Real.exp (-(t j * x)) ∂expMeasure 1 := by
    refine integral_mono_ae ?_ (integrable_comb 5 c t ht) (ae_of_all _ fun x => ?_)
    · refine integrable_bdd (C := 1) (by have := measurable_gt β N; fun_prop) fun x hx => ?_
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [gt_nonneg h0 N x]
    · refine (exp_neg_gt h0).trans (le_of_eq ?_)
      have e : ∀ j : ℕ, Real.exp (-(j * (β * N) * x)) = Real.exp (-(β * N * x)) ^ j := fun j => by
        rw [← Real.exp_nat_mul]; congr 1; ring
      simp only [sum_range_succ, range_zero, sum_empty, c, t, e]
      norm_num
      ring
  refine hle.trans ?_
  rw [integral_comb _ _ _ ht]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hs : ∑ j ∈ range 5, c j / (1 + t j)
      = 1 - β * (1 / (1 + β * N)) + β ^ 2 / 2 * (1 / (1 + 2 * (β * N)))
      - β ^ 3 / 6 * (1 / (1 + 3 * (β * N))) + β ^ 4 / 24 * (1 / (1 + 4 * (β * N))) := by
    simp only [sum_range_succ, range_zero, sum_empty, c, t]
    norm_num
    ring
  rw [hs]
  have l1 := inv_lower hbN
  have u2 := inv_upper (a := 2 * (β * N)) (by positivity)
  have l3 := inv_lower (a := 3 * (β * N)) (by positivity)
  have u4 := inv_upper (a := 4 * (β * N)) (by positivity)
  have v1 := mul_le_mul_of_nonneg_left l1 h0.le
  have v2 := mul_le_mul_of_nonneg_left u2 (by positivity : 0 ≤ β ^ 2 / 2)
  have v3 := mul_le_mul_of_nonneg_left l3 (by positivity : 0 ≤ β ^ 3 / 6)
  have v4 := mul_le_mul_of_nonneg_left u4 (by positivity : 0 ≤ β ^ 4 / 24)
  have key : 1 - β * (1 / (β * N) - (1 / (β * N)) ^ 2) + β ^ 2 / 2 * (1 / (2 * (β * N)))
      - β ^ 3 / 6 * (1 / (3 * (β * N)) - (1 / (3 * (β * N))) ^ 2) + β ^ 4 / 24 * (1 / (4 * (β * N)))
      ≤ -((Pp β - 2 / β / N) / N) + 1 := by
    have : -((Pp β - 2 / β / N) / N) + 1 - (1 - β * (1 / (β * N) - (1 / (β * N)) ^ 2)
      + β ^ 2 / 2 * (1 / (2 * (β * N)))
      - β ^ 3 / 6 * (1 / (3 * (β * N)) - (1 / (3 * (β * N))) ^ 2) + β ^ 4 / 24 * (1 / (4 * (β * N))))
      = (1 - β ^ 2 / 54) / (β * N ^ 2) := by
      unfold Pp; field_simp; ring
    have h2 : 0 ≤ (1 - β ^ 2 / 54) / (β * N ^ 2) := div_nonneg (by nlinarith) (by positivity)
    linarith
  linarith

/-- Cells of the assignment. -/
lemma int_on {β N : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (hN : 0 < N) :
    ∫ x, Real.exp (-gt β N x - β * N * x) ∂expMeasure 1 ≤ (Dp β + 1 / N) / (β * N) := by
  have hbN : 0 < β * N := mul_pos h0 hN
  let c : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then -β else if j = 2 then β ^ 2 / 2
    else if j = 3 then -(β ^ 3 / 6) else β ^ 4 / 24
  let t : ℕ → ℝ := fun j => (j + 1 : ℕ) * (β * N)
  have ht : ∀ j, 0 ≤ t j := fun j => by positivity
  have hle : ∫ x, Real.exp (-gt β N x - β * N * x) ∂expMeasure 1
      ≤ ∫ x, ∑ j ∈ range 5, c j * Real.exp (-(t j * x)) ∂expMeasure 1 := by
    refine integral_mono_ae ?_ (integrable_comb 5 c t ht) (ae_of_all _ fun x => ?_)
    · refine integrable_bdd (C := 1) (by have := measurable_gt β N; fun_prop) fun x hx => ?_
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have := mul_nonneg hbN.le hx
      linarith [gt_nonneg h0 N x]
    · have h := mul_le_mul_of_nonneg_right (exp_neg_gt (N := N) (x := x) h0)
        (Real.exp_pos (-(β * N * x))).le
      rw [← Real.exp_add, ← sub_eq_add_neg] at h
      refine h.trans (le_of_eq ?_)
      have e : ∀ j : ℕ, Real.exp (-(j * (β * N) * x)) = Real.exp (-(β * N * x)) ^ j := fun j => by
        rw [← Real.exp_nat_mul]; congr 1; ring
      simp only [sum_range_succ, range_zero, sum_empty, c, t, e]
      norm_num
      ring
  refine hle.trans ?_
  rw [integral_comb _ _ _ ht]
  have hs : ∑ j ∈ range 5, c j / (1 + t j)
      = 1 / (1 + β * N) - β * (1 / (1 + 2 * (β * N))) + β ^ 2 / 2 * (1 / (1 + 3 * (β * N)))
      - β ^ 3 / 6 * (1 / (1 + 4 * (β * N))) + β ^ 4 / 24 * (1 / (1 + 5 * (β * N))) := by
    simp only [sum_range_succ, range_zero, sum_empty, c, t]
    norm_num
    ring
  rw [hs]
  have u1 := inv_upper hbN
  have l2 := inv_lower (a := 2 * (β * N)) (by positivity)
  have u3 := inv_upper (a := 3 * (β * N)) (by positivity)
  have l4 := inv_lower (a := 4 * (β * N)) (by positivity)
  have u5 := inv_upper (a := 5 * (β * N)) (by positivity)
  have v2 := mul_le_mul_of_nonneg_left l2 h0.le
  have v3 := mul_le_mul_of_nonneg_left u3 (by positivity : 0 ≤ β ^ 2 / 2)
  have v4 := mul_le_mul_of_nonneg_left l4 (by positivity : 0 ≤ β ^ 3 / 6)
  have v5 := mul_le_mul_of_nonneg_left u5 (by positivity : 0 ≤ β ^ 4 / 24)
  have key : 1 / (β * N) - β * (1 / (2 * (β * N)) - (1 / (2 * (β * N))) ^ 2)
      + β ^ 2 / 2 * (1 / (3 * (β * N)))
      - β ^ 3 / 6 * (1 / (4 * (β * N)) - (1 / (4 * (β * N))) ^ 2) + β ^ 4 / 24 * (1 / (5 * (β * N)))
      ≤ (Dp β + 1 / N) / (β * N) := by
    have : (Dp β + 1 / N) / (β * N) - (1 / (β * N) - β * (1 / (2 * (β * N)) - (1 / (2 * (β * N))) ^ 2)
      + β ^ 2 / 2 * (1 / (3 * (β * N)))
      - β ^ 3 / 6 * (1 / (4 * (β * N)) - (1 / (4 * (β * N))) ^ 2) + β ^ 4 / 24 * (1 / (5 * (β * N))))
      = (3 / 4 - β ^ 2 / 96) / (β * N ^ 2) := by
      unfold Dp; field_simp; ring
    have h2 : 0 ≤ (3 / 4 - β ^ 2 / 96) / (β * N ^ 2) := div_nonneg (by nlinarith) (by positivity)
    linarith
  linarith

end MultiIndex
