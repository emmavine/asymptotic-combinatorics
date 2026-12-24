module

public import MultiIndex.Defs

/-!
# The skeleton: the theorem follows from the steps

Every step of the proof appears here as an explicit hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace MultiIndex

variable {k n r : ℕ}

lemma Good.mono {γ γ' v v' δ δ' : ℝ} (h : Good k n r γ v δ) (hγ : γ ≤ γ') (hv0 : 0 ≤ v)
    (hv : v ≤ v') (hδ : δ ≤ δ') : Good k n r γ' v' δ' := by
  intro G T h1 h2 h3
  have h4 := h G T h1 h2 ((mul_le_mul_of_nonneg_right hγ (by positivity)).trans h3)
  have hsub : {w : Cell k n → ℝ | ∀ σ ∈ G, v' ^ 2 < ∑ e ∈ T σ, w e} ⊆
      {w | ∀ σ ∈ G, v ^ 2 < ∑ e ∈ T σ, w e} := by
    intro w hw σ hσ
    exact (pow_le_pow_left₀ hv0 hv 2).trans_lt (hw σ hσ)
  exact (measureReal_mono hsub).trans (h4.trans hδ)

lemma term_nonneg {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 0 ≤ term k n r b j := by
  unfold term; positivity

lemma Sfrag_nonneg {r' : ℕ} {b : ℝ} (hb : 0 ≤ b) : 0 ≤ Sfrag k n r r' b :=
  sum_nonneg fun j _ => term_nonneg hb j

lemma scale_pos (hn : 1 ≤ n) : 0 < scale k n := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  unfold scale; positivity

lemma AGood.mono {ρ u u' : ℝ} (h : AGood k ρ u) (hu : u ≤ u') : AGood k ρ u' :=
  fun γ hγ ε hε v hv => h γ hγ ε hε v (hu.trans_lt hv)

/-- One stage. -/
lemma AGood.step (hfrag : FragStep) (hexp : ExponentStep) {ρ ρ' c u : ℝ} (hk : 3 ≤ k)
    (h0 : 0 < ρ') (h1 : ρ' < ρ) (h2 : ρ ≤ 1) (hc : 0 < c) (hu : 0 ≤ u)
    (hL : ∀ τ ∈ Set.Icc ρ' ρ, Lam k ρ τ ≤ Real.log c) (h : AGood k ρ' u) :
    AGood k ρ (√c + u) := by
  intro γ hγ ε hε v hv
  set a : ℝ := (v - √c - u) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set c' : ℝ := (√c + a) ^ 2 with hc'
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  have hcc : c < c' := by
    have h3 := Real.sq_sqrt hc.le
    rw [hc']; nlinarith
  have hsc' : √c' = √c + a := Real.sqrt_sq (by positivity)
  set η : ℝ := min (ε / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hη2 : η ≤ ε / 2 := min_le_left _ _
  have hS := (hexp k ρ ρ' c c' hk h0 h1 h2 hc hcc hL).const_mul (Real.exp (2 * c') / γ)
  rw [mul_zero] at hS
  have hγ' : 0 < γ / 2 := by linarith
  filter_upwards [h (γ / 2) hγ' (ε / 2) (by linarith) (u + a) (by linarith),
    hS.eventually_le_const (show 0 < η ^ 4 / 4 by positivity), eventually_ge_atTop 1]
    with n hg hs hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) ^ (k - 2) := by positivity
  have hp1 : 1 ≤ (n:ℝ) ^ (k - 2) := one_le_pow₀ (by exact_mod_cast hn)
  have hc0 : 0 < c' := hc.trans hcc
  have hb0 : 0 < c' / (n:ℝ) ^ (k - 2) := by positivity
  have hsb : √(c' / (n:ℝ) ^ (k - 2)) = √c' * scale k n := by
    unfold scale; rw [← Real.sqrt_mul hc0.le, mul_one_div]
  have hg' : Good k n ⌊ρ' * n⌋₊ (γ * (1 - η)) ((u + a) * scale k n) (ε / 2) :=
    hg.mono (by nlinarith) (mul_nonneg (by linarith) (scale_pos hn).le) le_rfl le_rfl
  have key := hfrag k n ⌊ρ * n⌋₊ ⌊ρ' * n⌋₊ (c' / (n:ℝ) ^ (k - 2)) γ η ((u + a) * scale k n) (ε / 2)
    (by omega) (Nat.floor_le_of_le (by nlinarith)) hb0 hγ hη0 (by linarith)
    (mul_pos (by linarith) (scale_pos hn)) ?_ hg'
  · refine key.mono le_rfl (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by linarith)
      (scale_pos hn).le)) (le_of_eq ?_) (by linarith)
    rw [hsb, hsc', ← add_mul]; congr 1; rw [ha]; ring
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Sfrag_nonneg hb0.le)) hs
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hγ.le
    have := div_le_self hc0.le hp1
    linarith

/-- A geometric sequence of stages. -/
lemma AGood.geom_steps (hfrag : FragStep) (hexp : ExponentStep) (htail : TailStep)
    (hoth : OtherStages) (hgg : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 → gg x ≤ gg y)
    {ρ q : ℝ} (hk : 3 ≤ k) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hkρ : (k - 1) * ρ ≤ 1) (hq0 : 0 < q)
    (hq1 : q < 1) : AGood k ρ (geom k ρ q) := by
  set M : ℝ := Real.exp ((1 - Real.log 2 - Real.log q - gg q - gg (q / 2)
    + (k - 1) * gg (q * ρ)) / 2) with hM
  have hM0 : 0 < M := Real.exp_pos _
  have hk1 : (0:ℝ) ≤ k - 1 := by
    have : (3:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hsq0 : 0 < √q := Real.sqrt_pos.2 hq0
  have hsq1 : √q < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hq1
  -- finitely many stages
  have fin : ∀ (i : ℕ) (x : ℝ), 0 < x → x ≤ ρ → (k - 1) * (q ^ i * x) ≤ 1 / 2 →
      AGood k x (√x * M * ∑ j ∈ range i, √q ^ j + 15 * √(q ^ i * x)) := by
    intro i
    induction i with
    | zero =>
      intro x hx0 _ hx
      simpa using htail k x hk hx0 (by simpa using hx)
    | succ i ih =>
      intro x hx0 hxρ hx
      have hqx : 0 < q * x := mul_pos hq0 hx0
      have hqx1 : q * x < x := by nlinarith
      have h := ih (q * x) hqx (by linarith) (by
        rw [show q ^ i * (q * x) = q ^ (i + 1) * x by ring]; exact hx)
      have hkx : (k - 1) * x ≤ 1 := (mul_le_mul_of_nonneg_left hxρ hk1).trans hkρ
      have hc : ∀ τ ∈ Set.Icc (q * x) x, Lam k x τ ≤ Real.log (x * M ^ 2) := by
        intro τ hτ
        refine (hoth k x (q * x) hk hqx hqx1.le (by linarith) hkx τ hτ).trans ?_
        rw [Real.log_mul hx0.ne' (by positivity), Real.log_pow, hM, Real.log_exp]
        unfold Lam
        rw [mul_div_cancel_right₀ _ hx0.ne', Real.log_mul hq0.ne' hx0.ne',
          show q * x / (2 * x) = q / 2 by field_simp]
        have := mul_le_mul_of_nonneg_left (hgg (q * x) (q * ρ) hqx
          (mul_le_mul_of_nonneg_left hxρ hq0.le) (by nlinarith)) hk1
        push_cast
        linarith
      have h' := h.step hfrag hexp hk hqx hqx1 (by linarith) (by positivity)
        (add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun j _ => by positivity))
          (by positivity)) hc
      refine h'.mono (le_of_eq ?_)
      rw [Real.sqrt_mul hx0.le, Real.sqrt_sq hM0.le, Real.sqrt_mul hq0.le, sum_range_succ',
        show q ^ i * (q * x) = q ^ (i + 1) * x by ring]
      have : ∑ j ∈ range i, √q ^ (j + 1) = √q * ∑ j ∈ range i, √q ^ j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [this]; ring
  intro γ hγ ε hε v hv
  have hlim : Tendsto (fun i : ℕ => q ^ i * ρ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const ρ
  have l1 : ∀ᶠ i : ℕ in atTop, (k - 1) * (q ^ i * ρ) ≤ 1 / 2 := by
    have := hlim.const_mul ((k:ℝ) - 1)
    rw [mul_zero] at this
    exact this.eventually_le_const (by norm_num)
  have l2 : ∀ᶠ i : ℕ in atTop, geom k ρ q + 15 * √(q ^ i * ρ) < v := by
    have h3 : Tendsto (fun i : ℕ => geom k ρ q + 15 * √(q ^ i * ρ)) atTop
        (𝓝 (geom k ρ q + 15 * √0)) :=
      ((Real.continuous_sqrt.tendsto 0).comp hlim |>.const_mul 15).const_add _
    rw [Real.sqrt_zero, mul_zero, add_zero] at h3
    exact h3.eventually_lt_const hv
  obtain ⟨i, h4, h5⟩ := (l1.and l2).exists
  refine fin i ρ h0 le_rfl h4 γ hγ ε hε v (lt_of_le_of_lt ?_ h5)
  refine add_le_add ?_ le_rfl
  have hs : ∑ j ∈ range i, √q ^ j ≤ 1 / (1 - √q) := by
    rw [geom_sum_eq hsq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    linarith [pow_pos hsq0 i]
  calc √ρ * M * ∑ j ∈ range i, √q ^ j ≤ √ρ * M * (1 / (1 - √q)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = geom k ρ q := by unfold geom; rw [mul_one_div]

/-- From the first stage to the upper bound. -/
lemma upper_of_AGood {u K : ℝ} (h : AGood k 1 u)
    (hK : u ^ 2 < Real.exp ((k:ℝ) - 2) + K) :
    Tendsto (fun n => (costLaw k n).real
      {w | Real.exp ((k:ℝ) - 2) + K < (n:ℝ) ^ (k - 2) * minCost w}) atTop (𝓝 0) := by
  set V : ℝ := Real.exp ((k:ℝ) - 2) + K with hV
  have hV0 : 0 < V := (sq_nonneg u).trans_lt hK
  have huv : u < √V := Real.lt_sqrt_of_sq_lt hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := h 1 one_pos (ε / 2) (by linarith) (√V) huv
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 1))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hg, hn1⟩ := hn₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ?_ (show ε / 2 < ε by linarith)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  refine le_trans (measureReal_mono fun w hw => ?_) (hg univ (fun σ => cells σ)
    (fun σ _ => Subset.rfl) (fun σ _ => ?_) ?_)
  · intro σ _
    have hw' : V < (n:ℝ) ^ (k - 2) * minCost w := hw
    rw [← cost_eq]
    refine lt_of_lt_of_le ?_ (minCost_le w σ)
    rw [mul_pow, Real.sq_sqrt hV0.le, scale, Real.sq_sqrt (by positivity), mul_one_div,
      div_lt_iff₀ (by positivity), mul_comm]
    exact hw'
  · rw [card_cells, one_mul, Nat.floor_natCast]
  · rw [card_univ, card_assignment, one_mul, Nat.cast_pow]

/-- **The theorem from the steps.** -/
theorem statement_of_steps (hlow : LowerBound) (hfrag : FragStep) (hexp : ExponentStep)
    (htail : TailStep) (hfirst : FirstStage) (hoth : OtherStages)
    (hgg : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 → gg x ≤ gg y) {K : ℝ} (hnum : Numeric K) :
    StatementWith K := by
  intro k hk
  obtain ⟨ρ₁, ρ₂, q, h2, h21, h1, hq0, hq1, hkρ, hU⟩ := hnum k hk
  have h10 : 0 < ρ₁ := h2.trans h21
  have hk1 : (0:ℝ) ≤ k - 1 := by
    have : (3:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hgeom0 : 0 ≤ geom k ρ₂ q := by
    have hsq1 : √q < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hq1
    unfold geom
    exact div_nonneg (by positivity) (by linarith)
  have g2 := AGood.geom_steps hfrag hexp htail hoth hgg hk h2 (h21.le.trans h1.le)
    ((mul_le_mul_of_nonneg_left h21.le hk1).trans hkρ) hq0 hq1
  have g1 := g2.step hfrag hexp hk h2 h21 h1.le (Real.exp_pos (Lam k ρ₁ ρ₂)) hgeom0
    (fun τ hτ => by
      rw [Real.log_exp]; exact hoth k ρ₁ ρ₂ hk h2 h21.le h1.le hkρ τ hτ)
  have g0 := g1.step hfrag hexp hk h10 h1 le_rfl
    (Real.exp_pos (max ((k:ℝ) - 2) (Lam k 1 ρ₁))) (add_nonneg (Real.sqrt_nonneg _) hgeom0)
    (fun τ hτ => by rw [Real.log_exp]; exact hfirst k ρ₁ hk h10 h1.le τ hτ)
  rw [← Real.exp_half, ← Real.exp_half, ← add_assoc] at g0
  have hup := upper_of_AGood g0 hU
  have hlo := hlow k hk
  have hsum := (hlo.add hup).const_sub 1
  rw [add_zero, sub_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsum tendsto_const_nhds (fun n => ?_)
    fun n => measureReal_le_one
  have hc : (window k n K)ᶜ ⊆ {w | (n:ℝ) ^ (k - 2) * minCost w < Real.exp ((k:ℝ) - 2) + 1 / 4} ∪
      {w | Real.exp ((k:ℝ) - 2) + K < (n:ℝ) ^ (k - 2) * minCost w} := by
    intro w hw
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hw ⟨not_lt.1 h.1, not_lt.1 h.2⟩
  have h3 := (measureReal_mono (μ := costLaw k n) hc).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub (measurableSet_window K)] at h3
  change 1 - _ ≤ _
  linarith

end MultiIndex
