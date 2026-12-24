module

public import MultiIndex.LowerBound

/-!
# The lower bound: assembly
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace MultiIndex

variable {k n : ℕ}

/-- A polynomial does not compensate an exponential. -/
lemma tendsto_poly_exp (d : ℕ) (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => Real.exp (C + d * Real.log (n + 1) - a * n)) atTop (𝓝 0) := by
  have hr : |Real.exp (-a)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one d hr).comp (tendsto_add_atTop_nat 1)
  have h2 := h1.const_mul (Real.exp (C + a))
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp]
  rw [← Real.exp_nat_mul, show ((n + 1 : ℕ) : ℝ) ^ d = Real.exp (d * Real.log (n + 1)) by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]; push_cast; rfl,
    ← Real.exp_add, ← Real.exp_add]
  congr 1; push_cast; ring

/-- The cells of an assignment. -/
def cells (σ : Assignment k n) : Finset (Cell k n) := univ.image (cell σ)

lemma cell_injective (σ : Assignment k n) : Function.Injective (cell σ) :=
  fun _ _ h => congrArg Prod.fst h

lemma card_cells (σ : Assignment k n) : #(cells σ) = n := by
  rw [cells, card_image_of_injective _ (cell_injective σ), card_univ, Fintype.card_fin]

lemma cost_eq (w : Cell k n → ℝ) (σ : Assignment k n) : cost w σ = ∑ e ∈ cells σ, w e :=
  cost_eq_sum w σ

lemma card_cell : Fintype.card (Cell k n) = n * n ^ (k - 1) := by
  simp [Cell]

/-- The typical event. -/
lemma chernoff (hn : 1 ≤ n) {β ε : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (he : 0 < ε) (he1 : ε ≤ 1) :
    (costLaw k n).real {w | n * (1 + ε) < ∑ e, gt β ((n:ℝ) ^ (k - 1)) (w e)}
      ≤ Real.exp (-(n * ε ^ 2 / 2)) := by
  set N : ℝ := (n:ℝ) ^ (k - 1) with hN
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hN0 : 0 < N := by positivity
  have h := prob_le_prod (E := Cell k n) (A := {w | n * (1 + ε) < ∑ e, gt β N (w e)})
    (f := fun _ x => Real.exp (ε * gt β N x)) (C := Real.exp (-(ε * (n * (1 + ε)))))
    (Real.exp_pos _).le (fun _ => ?_) (fun _ _ => (Real.exp_pos _).le) (fun w _ hw => ?_)
  · refine h.trans ?_
    have h2 : ∏ _e : Cell k n, ∫ x, Real.exp (ε * gt β N x) ∂expMeasure 1
        ≤ ∏ _e : Cell k n, Real.exp ((ε + ε ^ 2 / 2) / N) :=
      Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
        fun _ _ => int_exp_pos h0 h1 hN0 he he1
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [prod_const, card_univ, card_cell, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    rw [← hN]; field_simp; ring
  · refine integrable_bdd (C := Real.exp 1) (by have := measurable_gt β N; fun_prop) fun x hx => ?_
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have := gt_le h0 hN0 hx
    have := gt_nonneg h0 N x
    nlinarith
  · rw [← Real.exp_sum, ← mul_sum, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have hw' : n * (1 + ε) < ∑ e, gt β N (w e) := hw
    have := mul_le_mul_of_nonneg_left hw'.le he.le
    linarith

/-- One assignment. -/
lemma per_assignment (hn : 1 ≤ n) {β ε c : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (σ : Assignment k n) :
    (costLaw k n).real {w | ∑ e, gt β ((n:ℝ) ^ (k - 1)) (w e) ≤ n * (1 + ε) ∧
        cost w σ ≤ c * n / (n:ℝ) ^ (k - 1)}
      ≤ Real.exp (n * (1 + ε) + β * c * n) *
        (((Dp β + 1 / (n:ℝ) ^ (k - 1)) / (β * (n:ℝ) ^ (k - 1))) ^ n *
          Real.exp (-((Pp β - 2 / β / (n:ℝ) ^ (k - 1)) / (n:ℝ) ^ (k - 1))) ^ (n * n ^ (k - 1) - n)) := by
  classical
  set N : ℝ := (n:ℝ) ^ (k - 1) with hN
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hN0 : 0 < N := by positivity
  have hbN : 0 < β * N := mul_pos h0 hN0
  let f : Cell k n → ℝ → ℝ := fun e x =>
    if e ∈ cells σ then Real.exp (-gt β N x - β * N * x) else Real.exp (-gt β N x)
  have h := prob_le_prod (E := Cell k n)
    (A := {w | ∑ e, gt β N (w e) ≤ n * (1 + ε) ∧ cost w σ ≤ c * n / N})
    (f := f) (C := Real.exp (n * (1 + ε) + β * c * n))
    (Real.exp_pos _).le (fun e => ?_) (fun e x => ?_) (fun w _ hw => ?_)
  · refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have h2 : ∏ e, ∫ x, f e x ∂expMeasure 1 ≤ ∏ e, (if e ∈ cells σ then
        (Dp β + 1 / N) / (β * N) else Real.exp (-((Pp β - 2 / β / N) / N))) := by
      refine Finset.prod_le_prod₀ (fun e _ => integral_nonneg fun x => ?_) fun e _ => ?_
      · simp only [f]; split_ifs <;> exact (Real.exp_pos _).le
      · by_cases he : e ∈ cells σ
        · simp only [f, ite_eq_left he]; exact int_on h0 h1 hN0
        · simp only [f, ite_eq_right he]; exact int_off h0 h1 hN0
    refine h2.trans (le_of_eq ?_)
    rw [prod_ite, prod_const, prod_const]
    have c1 : #{e | e ∈ cells σ} = n := by
      rw [show ({e | e ∈ cells σ} : Finset (Cell k n)) = cells σ by ext; simp, card_cells]
    have c2 : #{e | e ∉ cells σ} = n * n ^ (k - 1) - n := by
      rw [show ({e | e ∉ cells σ} : Finset (Cell k n)) = (cells σ)ᶜ by ext; simp, card_compl,
        card_cells, card_cell]
    rw [c1, c2]
  · simp only [f]
    split_ifs
    · refine integrable_bdd (C := 1) (by have := measurable_gt β N; fun_prop) fun x hx => ?_
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have := mul_nonneg hbN.le hx
      linarith [gt_nonneg h0 N x]
    · refine integrable_bdd (C := 1) (by have := measurable_gt β N; fun_prop) fun x hx => ?_
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [gt_nonneg h0 N x]
  · simp only [f]; split_ifs <;> exact (Real.exp_pos _).le
  · have e1 : ∏ e, f e (w e) = Real.exp (-∑ e, gt β N (w e) - β * N * cost w σ) := by
      have : ∀ e, f e (w e) = Real.exp (-gt β N (w e) - if e ∈ cells σ then β * N * w e else 0) := by
        intro e; simp only [f]; split_ifs <;> simp
      rw [prod_congr rfl fun e _ => this e, ← Real.exp_sum, sum_sub_distrib, sum_neg_distrib,
        sum_ite_mem, univ_inter, cost_eq, mul_sum]
    rw [e1, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have h3 := mul_le_mul_of_nonneg_left hw.2 hbN.le
    have h4 : β * N * (c * n / N) = β * c * n := by field_simp
    linarith [hw.1]

/-- The finite bound. -/
lemma lower_finite (hk : 2 ≤ k) (hn : 1 ≤ n) {β ε : ℝ} (hβ : β = Real.exp (-((k:ℝ) - 2)))
    (h1 : β ≤ 1 / 2) (he : 0 < ε) (he1 : ε ≤ 1)
    (hD : Dp β + 1 / (n:ℝ) ^ (k - 1) ≤ Real.exp (-Fp β - 4 * ε)) :
    (costLaw k n).real {w | (n:ℝ) ^ (k - 2) * minCost w < Real.exp ((k:ℝ) - 2) + 1 / 4}
      ≤ Real.exp (-(n * ε ^ 2 / 2)) +
        Real.exp (((k - 1 : ℕ) + (1 + 2 / β)) + (k - 1 : ℕ) * Real.log (n + 1) - 3 * ε * n) := by
  have h0 : 0 < β := hβ ▸ Real.exp_pos _
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  set N : ℝ := (n:ℝ) ^ (d + 2 - 1) with hN
  have hN0 : 0 < N := by positivity
  have hNd : N = n * (n:ℝ) ^ d := by rw [hN, show d + 2 - 1 = d + 1 by omega, pow_succ']
  have hNn : (n:ℝ) ≤ N := by
    rw [hNd]; exact le_mul_of_one_le_right hn0.le (one_le_pow₀ (by exact_mod_cast hn))
  set c : ℝ := 1 / β + 1 / 4 with hc
  have hβi : Real.exp (((d + 2 : ℕ):ℝ) - 2) = 1 / β := by rw [hβ, Real.exp_neg]; simp
  set T : Set (Cell (d + 2) n → ℝ) := {w | n * (1 + ε) < ∑ e, gt β N (w e)} with hT
  have hsub : {w : Cell (d + 2) n → ℝ | (n:ℝ) ^ (d + 2 - 2) * minCost w
      < Real.exp (((d + 2 : ℕ):ℝ) - 2) + 1 / 4} ⊆
      T ∪ ⋃ σ ∈ (univ : Finset (Assignment (d + 2) n)),
        {w | ∑ e, gt β N (w e) ≤ n * (1 + ε) ∧ cost w σ ≤ c * n / N} := by
    intro w hw
    rw [Set.mem_ofPred_eq, hβi, ← hc, Nat.add_sub_cancel] at hw
    by_cases ht : w ∈ T
    · exact Or.inl ht
    · obtain ⟨σ, hσ⟩ := exists_minCost w
      refine Or.inr (Set.mem_iUnion₂.2 ⟨σ, mem_univ _, not_lt.1 ht, ?_⟩)
      rw [← hσ, le_div_iff₀ hN0, hNd]
      nlinarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · exact chernoff hn h0 (by linarith) he he1
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun σ _ => per_assignment (c := c) (ε := ε) hn h0 (by linarith) σ).trans ?_
  rw [sum_const, card_univ, card_assignment, nsmul_eq_mul, ← hN]
  -- everything is an exponential
  have hNe : N = Real.exp ((d + 1) * Real.log n) := by
    rw [hN, show d + 2 - 1 = d + 1 by omega,
      show ((d:ℝ) + 1) * Real.log n = ((d + 1 : ℕ):ℝ) * Real.log n by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log hn0]
  have f1 : (((n.factorial) ^ (d + 2 - 1) : ℕ) : ℝ)
      ≤ Real.exp ((d + 1) * (n * Real.log n - n + Real.log (n + 1) + 1)) := by
    rw [show d + 2 - 1 = d + 1 by omega, Nat.cast_pow,
      show ((d:ℝ) + 1) * (n * Real.log n - n + Real.log (n + 1) + 1)
        = ((d + 1 : ℕ):ℝ) * (n * Real.log n - n + Real.log (n + 1) + 1) by push_cast; rfl,
      Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [← Real.exp_log (show (0:ℝ) < n.factorial by positivity)]
    exact Real.exp_le_exp.2 (log_factorial_le n)
  have hD0 : 0 ≤ (Dp β + 1 / N) / (β * N) := by
    refine div_nonneg (add_nonneg ?_ (by positivity)) (by positivity)
    unfold Dp
    have : β ^ 3 ≤ β ^ 2 * 1 := by nlinarith [sq_nonneg β]
    have : 0 ≤ β ^ 4 := by positivity
    nlinarith [sq_nonneg β]
  have f2 : ((Dp β + 1 / N) / (β * N)) ^ n
      ≤ Real.exp (n * (-Fp β - 4 * ε + d - (d + 1) * Real.log n)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ hD0 ?_ _
    rw [div_le_iff₀ (by positivity)]
    refine hD.trans (le_of_eq ?_)
    rw [hβ, hNe, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  have f3 : Real.exp (-((Pp β - 2 / β / N) / N)) ^ (n * n ^ (d + 2 - 1) - n)
      ≤ Real.exp (-(n * Pp β) + (1 + 2 / β)) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have hge : n ≤ n * n ^ (d + 2 - 1) := Nat.le_mul_of_pos_right _ (by positivity)
    rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_pow, ← hN]
    have hP1 : Pp β ≤ 1 := by
      unfold Pp
      have : 0 ≤ β ^ 3 := by positivity
      nlinarith
    have hP0 : 0 ≤ 2 / β := by positivity
    have e : (n * N - n) * -((Pp β - 2 / β / N) / N)
        = -(n * Pp β) + (n / N) * (Pp β + 2 / β) - (n / N) * (2 / β / N) := by
      field_simp; ring
    rw [e]
    have q1 : (n:ℝ) / N ≤ 1 := (div_le_one hN0).2 hNn
    have q0 : (0:ℝ) ≤ n / N := by positivity
    have q2 : 0 ≤ (n / N) * (2 / β / N) := by positivity
    have q3 : (n / N) * (Pp β + 2 / β) ≤ 1 + 2 / β := by
      calc (n / N) * (Pp β + 2 / β) ≤ (n / N) * (1 + 2 / β) :=
            mul_le_mul_of_nonneg_left (by linarith) q0
        _ ≤ 1 * (1 + 2 / β) := mul_le_mul_of_nonneg_right q1 (by positivity)
        _ = _ := one_mul _
    linarith
  refine (mul_le_mul f1 (mul_le_mul_of_nonneg_left (mul_le_mul f2 f3 (by positivity)
    (Real.exp_pos _).le) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  have hbc : β * c = 1 + β / 4 := by rw [hc]; field_simp
  rw [hbc]
  rw [show d + 2 - 1 = d + 1 by omega]
  unfold Pp Fp
  push_cast
  ring

/-- **The lower bound.** -/
theorem lower_bound (hk : 3 ≤ k) :
    Tendsto (fun n => (costLaw k n).real
      {w | (n:ℝ) ^ (k - 2) * minCost w < Real.exp ((k:ℝ) - 2) + 1 / 4}) atTop (𝓝 0) := by
  set β : ℝ := Real.exp (-((k:ℝ) - 2)) with hβ
  have h0 : 0 < β := Real.exp_pos _
  have h1 : β ≤ 1 / 2 := by
    have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
    calc β ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := Real.exp_neg_one_lt_half.le
  -- choice of ε
  have hcont : Tendsto (fun ε : ℝ => Real.exp (-Fp β - 4 * ε)) (𝓝[>] 0) (𝓝 (Real.exp (-Fp β))) := by
    have : Continuous fun ε : ℝ => Real.exp (-Fp β - 4 * ε) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  obtain ⟨ε, hε1, he, he1⟩ : ∃ ε : ℝ, Dp β < Real.exp (-Fp β - 4 * ε) ∧ 0 < ε ∧ ε ≤ 1 := by
    have a1 := hcont.eventually_const_lt (Dp_lt h0 h1)
    have a2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
    obtain ⟨ε, h, h'⟩ := (a1.and a2).exists
    exact ⟨ε, h, h'.1, h'.2⟩
  have hN : Tendsto (fun n : ℕ => Dp β + 1 / (n:ℝ) ^ (k - 1)) atTop (𝓝 (Dp β + 0)) := by
    refine Tendsto.const_add _ ?_
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at hN
  have b1 := tendsto_poly_exp 0 0 (a := ε ^ 2 / 2) (by positivity)
  have b2 := tendsto_poly_exp (k - 1) ((k - 1 : ℕ) + (1 + 2 / β)) (a := 3 * ε) (by positivity)
  have b := b1.add b2
  rw [add_zero] at b
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ b
  filter_upwards [hN.eventually_lt_const hε1, eventually_ge_atTop 1] with n h2 hn
  refine (lower_finite (by omega) hn hβ h1 he he1 h2.le).trans (le_of_eq ?_)
  congr 2
  simp; ring

end MultiIndex
