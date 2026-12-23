module

public import Tours.GoodEvent

/-!
# The upper bound for bounded costs (Section 6)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace Tours

variable {s : ℝ} {ρ : Measure ℝ}

/-! ## The quantile function of a bounded law -/

lemma gF_zero (h : IsCostLaw s ρ) : gF ρ 0 = 0 :=
  le_antisymm ((gF_le_iff h le_rfl 0).2 (by simp)) (gF_nonneg _)

lemma gF_bound (hs : 0 < s) (h : IsCostLaw s ρ) {Z : ℝ} (hZ : ρ (Set.Ioi Z) = 0) :
    (∀ y, gF ρ y ≤ max Z 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ y, 0 ≤ y → gF ρ y ≤ C * y ^ (1/s) := by
  have := h.prob
  have hF : ρ.real (Set.Iic (max Z 0)) = 1 := by
    have h1 : ρ (Set.Iic (max Z 0))ᶜ = 0 := measure_mono_null (fun x hx => by
      rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx
      exact lt_of_le_of_lt (le_max_left _ _) hx) hZ
    have h2 := (prob_compl_eq_zero_iff (measurableSet_Iic (a := max Z 0))).1 h1
    rw [measureReal_def, h2, ENNReal.toReal_one]
  have hle : ∀ y, gF ρ y ≤ max Z 0 := fun y => by
    rw [gF_le_iff h (le_max_right _ _), hF]; linarith [Real.exp_pos (-y)]
  refine ⟨hle, ?_⟩
  have h1 := (gF_asymp hs h).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
  obtain ⟨y₀, hy₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hy₀ : 0 < y₀ := hy₀
  have hyp : 0 < y₀ ^ (1/s) := by positivity
  refine ⟨2 + max Z 0 / y₀ ^ (1/s), by have := le_max_right Z 0; positivity, fun y hy => ?_⟩
  have hys : 0 ≤ y ^ (1/s) := by positivity
  have hZ0 : 0 ≤ max Z 0 / y₀ ^ (1/s) := by have := le_max_right Z 0; positivity
  rcases hy.eq_or_lt with h0 | h0
  · rw [← h0, gF_zero h]; positivity
  by_cases hlt : y < y₀
  · have h2 : gF ρ y / y ^ (1/s) < 2 := hsub ⟨h0, hlt⟩
    rw [div_lt_iff₀ (by positivity)] at h2
    nlinarith
  · rw [not_lt] at hlt
    refine (hle y).trans ?_
    have h3 : y₀ ^ (1/s) ≤ y ^ (1/s) := Real.rpow_le_rpow hy₀.le hlt (by positivity)
    calc max Z 0 = max Z 0 / y₀ ^ (1/s) * y₀ ^ (1/s) := by field_simp
      _ ≤ max Z 0 / y₀ ^ (1/s) * y ^ (1/s) := by gcongr
      _ ≤ _ := by nlinarith

lemma gF_ratio (hs : 0 < s) (h : IsCostLaw s ρ) {θ c : ℝ} (h1 : θ < 1) (h0 : 0 ≤ θ)
    (hc : (1 / (1 - θ)) ^ (1/s) < c) : ∃ y₀ : ℝ, 0 < y₀ ∧
      ∀ y, 0 ≤ y → y < y₀ → gF ρ (y / (1 - θ)) ≤ c * gF ρ y := by
  have hθ : 0 < 1 - θ := by linarith
  have ha := gF_asymp hs h
  have hb : Tendsto (fun y => gF ρ (y / (1 - θ)) / (y / (1 - θ)) ^ (1/s)) (𝓝[>] 0) (𝓝 1) := by
    refine ha.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun y : ℝ => y / (1 - θ)) (𝓝 0) (𝓝 (0 / (1 - θ))) :=
        tendsto_id.div_const _
      rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y) using div_pos hy hθ
  have hq := (hb.div ha one_ne_zero).mul_const ((1 / (1 - θ)) ^ (1/s))
  rw [div_one, one_mul] at hq
  have h2 := (hq.eventually (gt_mem_nhds hc)).and (ha.eventually (lt_mem_nhds
    (show (0:ℝ) < 1 by norm_num)))
  obtain ⟨y₀, hy₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨y₀, hy₀, fun y hy hlt => ?_⟩
  rcases hy.eq_or_lt with h3 | h3
  · rw [← h3, zero_div, gF_zero h, mul_zero]
  obtain ⟨h4, h5⟩ := hsub ⟨h3, hlt⟩
  have hyp : 0 < y ^ (1/s) := by positivity
  have hg : 0 < gF ρ y := by
    have := mul_pos h5 hyp; rwa [div_mul_cancel₀ _ hyp.ne'] at this
  have h6 : gF ρ (y / (1 - θ)) / (y / (1 - θ)) ^ (1/s) / (gF ρ y / y ^ (1/s))
      * (1 / (1 - θ)) ^ (1/s) = gF ρ (y / (1 - θ)) / gF ρ y := by
    have h7 : (y / (1 - θ)) ^ (1/s) = y ^ (1/s) * (1 / (1 - θ)) ^ (1/s) := by
      rw [div_eq_mul_one_div, Real.mul_rpow h3.le (by positivity)]
    have : (1 / (1 - θ)) ^ (1/s) ≠ 0 := by positivity
    rw [h7]; field_simp
  simp only [Pi.div_apply] at h4
  rw [h6, div_lt_iff₀ hg] at h4
  exact h4.le

/-! ## Moments of the least entries -/

lemma integrable_exp_rpow {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun t : ℝ => (max t 0) ^ a) (expMeasure 1) := by
  have h1 := integrable_rpow_gam (r := 1) le_rfl (a := a) (by linarith)
  have h2 : gam 1 = expMeasure 1 := by simp [gam, expMeasure]
  rw [h2] at h1
  refine h1.congr ?_
  filter_upwards [exp_ae_nonneg] with t ht; rw [max_eq_left ht]

variable {n k : ℕ}

lemma measurable_rowMin (ℓ : Fin k) (u : Fin n) :
    Measurable fun y : Fin k × Fin n × Fin n → ℝ => rowMin y ℓ u :=
  Measurable.iInf fun v => measurable_pi_apply _

lemma measurable_colMin (ℓ : Fin k) (u : Fin n) :
    Measurable fun y : Fin k × Fin n × Fin n → ℝ => colMin y ℓ u :=
  Measurable.iInf fun v => measurable_pi_apply _

/-- `n` times the least entry of a row is an exponential variable. -/
lemma map_min (hn : 0 < n) {g : Fin n → Fin k × Fin n × Fin n} (hg : Function.Injective g) :
    MeasurePreserving (fun y : Fin k × Fin n × Fin n → ℝ => (n:ℝ) * ⨅ v, y (g v))
      (Measure.pi fun _ => expMeasure 1) (expMeasure 1) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := map_ymin (ι := Fin k × Fin n × Fin n) (r := fun _ => (1:ℝ)) (fun _ => one_pos)
    (univ.map ⟨g, hg⟩) (univ_nonempty.map)
  have h2 : ymin (fun _ : Fin k × Fin n × Fin n => (1:ℝ)) (univ.map ⟨g, hg⟩) (univ_nonempty.map)
      = fun y => (n:ℝ) * ⨅ v, y (g v) := by
    ext y
    unfold ymin
    congr 1
    · simp
    · rw [inf'_map, ← inf'_univ_eq_ciInf]
      refine inf'_congr _ rfl fun v _ => ?_
      simp
  rw [h2] at h1
  exact ⟨(Measurable.iInf (f := fun v (y : Fin k × Fin n × Fin n → ℝ) => y (g v))
    fun v => measurable_pi_apply (g v)).const_mul _, h1⟩

/-- The moments of the bounds for the arcs, uniformly in `n`. -/
lemma cJ_moment (hs : 0 < s) {A : ℝ} (hA : 0 ≤ A) {q : ℝ} (hq : 0 < q) (hn : 0 < n)
    {g : Fin n → Fin k × Fin n × Fin n} (hg : Function.Injective g) :
    Integrable (fun y : Fin k × Fin n × Fin n → ℝ => cJ s A (n-1) (⨅ v, y (g v)) ^ q)
      (Measure.pi fun _ => expMeasure 1) ∧
    ∫ y, cJ s A (n-1) (⨅ v, y (g v)) ^ q ∂(Measure.pi fun _ => expMeasure 1)
      ≤ A ^ q * ∫ t, (max t 0) ^ (q/s) ∂expMeasure 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hmp := map_min (k := k) hn hg
  have hi := integrable_exp_rpow (a := q/s) (by positivity)
  have hi2 := (hmp.integrable_comp hi.aestronglyMeasurable).2 hi
  have hd : ((n-1 : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hpt : ∀ y : Fin k × Fin n × Fin n → ℝ, cJ s A (n-1) (⨅ v, y (g v)) ^ q
      ≤ A ^ q * (max ((n:ℝ) * ⨅ v, y (g v)) 0) ^ (q/s) := by
    intro y
    set t := ⨅ v, y (g v)
    have ht : 0 ≤ max t 0 := le_max_right _ _
    have h1 : max ((n:ℝ) * t) 0 = n * max t 0 := by
      rw [mul_max_of_nonneg _ _ hn'.le, mul_zero]
    unfold cJ
    rw [Real.mul_rpow hA (by positivity), ← Real.rpow_mul (by positivity), h1,
      show 1/s*q = q/s by ring]
    gcongr
  have hm : Measurable fun y : Fin k × Fin n × Fin n → ℝ => cJ s A (n-1) (⨅ v, y (g v)) ^ q := by
    have : Measurable fun y : Fin k × Fin n × Fin n → ℝ => ⨅ v, y (g v) :=
      Measurable.iInf fun v => measurable_pi_apply _
    unfold cJ; fun_prop
  have hI : Integrable (fun y : Fin k × Fin n × Fin n → ℝ =>
      A ^ q * (max ((n:ℝ) * ⨅ v, y (g v)) 0) ^ (q/s)) (Measure.pi fun _ => expMeasure 1) :=
    hi2.const_mul _
  have hi3 := hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (cJ_nonneg hA _ _) _)]; exact hpt y)
  refine ⟨hi3, (integral_mono hi3 hI hpt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul]
  congr 1
  have := integral_map (μ := Measure.pi fun _ : Fin k × Fin n × Fin n => expMeasure 1)
    hmp.measurable.aemeasurable (f := fun t : ℝ => (max t 0) ^ (q/s))
    (by rw [hmp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hmp.map_eq] at this
  exact this.symm

lemma row_inj (ℓ : Fin k) (u : Fin n) : Function.Injective fun v : Fin n => (ℓ, u, v) :=
  fun a b h => by simpa using h
lemma col_inj (ℓ : Fin k) (u : Fin n) : Function.Injective fun v : Fin n => (ℓ, v, u) :=
  fun a b h => by simpa using h

/-- The mean of `R2`, and the moments of `R1`. -/
lemma R_moments (hs : 0 < s) {A : ℝ} (hA : 0 ≤ A) (k : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Integrable (fun y : Fin k × Fin n × Fin n → ℝ => R2 s A (n-1) y)
        (Measure.pi fun _ => expMeasure 1) ∧
      ∫ y : Fin k × Fin n × Fin n → ℝ, R2 s A (n-1) y ∂(Measure.pi fun _ => expMeasure 1)
        ≤ C * n ∧
      Integrable (fun y : Fin k × Fin n × Fin n → ℝ => (R1 s A (n-1) y / n) ^ q)
        (Measure.pi fun _ => expMeasure 1) ∧
      ∫ y : Fin k × Fin n × Fin n → ℝ, (R1 s A (n-1) y / n) ^ q
        ∂(Measure.pi fun _ => expMeasure 1) ≤ C := by
  set I2 := A ^ (2:ℝ) * ∫ t, (max t 0) ^ (2/s) ∂expMeasure 1 with hI2
  set Iq := A ^ q * ∫ t, (max t 0) ^ (q/s) ∂expMeasure 1 with hIq
  have hI2' : 0 ≤ I2 := mul_nonneg (by positivity)
    (integral_nonneg fun t => Real.rpow_nonneg (le_max_right _ _) _)
  have hIq' : 0 ≤ Iq := mul_nonneg (by positivity)
    (integral_nonneg fun t => Real.rpow_nonneg (le_max_right _ _) _)
  refine ⟨2 * k * I2 + (2 * k) ^ q * Iq + 1, by positivity, fun n hn => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set P : Measure (Fin k × Fin n × Fin n → ℝ) := Measure.pi fun _ => expMeasure 1 with hP
  have r2 := fun ℓ u => cJ_moment (k := k) hs hA two_pos hn (row_inj ℓ u)
  have c2 := fun ℓ u => cJ_moment (k := k) hs hA two_pos hn (col_inj ℓ u)
  have rq := fun ℓ u => cJ_moment (k := k) hs hA (q := q) (by linarith) hn (row_inj ℓ u)
  have cq := fun ℓ u => cJ_moment (k := k) hs hA (q := q) (by linarith) hn (col_inj ℓ u)
  simp only [Real.rpow_two] at r2 c2
  have r2 : ∀ (ℓ : Fin k) (u : Fin n), Integrable (fun y : Fin k × Fin n × Fin n → ℝ =>
      cJ s A (n-1) (rowMin y ℓ u) ^ 2) P ∧
      ∫ y, cJ s A (n-1) (rowMin y ℓ u) ^ 2 ∂P ≤ A ^ 2 * ∫ t, (max t 0) ^ (2/s) ∂expMeasure 1 := r2
  have c2 : ∀ (ℓ : Fin k) (u : Fin n), Integrable (fun y : Fin k × Fin n × Fin n → ℝ =>
      cJ s A (n-1) (colMin y ℓ u) ^ 2) P ∧
      ∫ y, cJ s A (n-1) (colMin y ℓ u) ^ 2 ∂P ≤ A ^ 2 * ∫ t, (max t 0) ^ (2/s) ∂expMeasure 1 := c2
  have hint2 : ∀ (ℓ : Fin k) (u : Fin n), Integrable (fun y : Fin k × Fin n × Fin n → ℝ =>
      cJ s A (n-1) (rowMin y ℓ u) ^ 2 + cJ s A (n-1) (colMin y ℓ u) ^ 2) P := fun ℓ u =>
    (r2 ℓ u).1.add (c2 ℓ u).1
  have hR2i : Integrable (fun y : Fin k × Fin n × Fin n → ℝ => R2 s A (n-1) y) P :=
    integrable_finsetSum _ fun ℓ _ => integrable_finsetSum _ fun u _ => hint2 ℓ u
  refine ⟨hR2i, ?_, ?_⟩
  · unfold R2
    rw [integral_finsetSum _ fun ℓ _ => integrable_finsetSum _ fun u _ => hint2 ℓ u]
    have h1 : ∀ ℓ : Fin k, ∫ y, ∑ u, (cJ s A (n-1) (rowMin y ℓ u) ^ 2
        + cJ s A (n-1) (colMin y ℓ u) ^ 2) ∂P ≤ n * (2 * I2) := by
      intro ℓ
      rw [integral_finsetSum _ fun u _ => hint2 ℓ u]
      refine (sum_le_sum (g := fun _ => 2 * I2) fun u _ => ?_).trans (by simp)
      rw [integral_add (r2 ℓ u).1 (c2 ℓ u).1]
      have := (r2 ℓ u).2; have := (c2 ℓ u).2
      rw [hI2, Real.rpow_two]; linarith
    refine (sum_le_sum fun ℓ _ => h1 ℓ).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 0 ≤ (2 * (k:ℝ)) ^ q * Iq := by positivity
    nlinarith
  · -- the power mean inequality
    set X := (univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin n)) with hX
    have hbase : ∀ y : Fin k × Fin n × Fin n → ℝ, R1 s A (n-1) y
        = ∑ p ∈ X ×ˢ (univ : Finset Bool),
          if p.2 then cJ s A (n-1) (rowMin y p.1.1 p.1.2) else cJ s A (n-1) (colMin y p.1.1 p.1.2) := by
      intro y
      rw [sum_product, hX, sum_product]
      unfold R1
      refine sum_congr rfl fun ℓ _ => sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_bool]; simp
    set Y := X ×ˢ (univ : Finset Bool) with hY
    have hYc : (#Y : ℝ) = 2 * k * n := by
      rw [hY, hX, card_product, card_product]; simp; ring
    set f : (Fin k × Fin n) × Bool → (Fin k × Fin n × Fin n → ℝ) → ℝ := fun p y =>
      if p.2 then cJ s A (n-1) (rowMin y p.1.1 p.1.2) else cJ s A (n-1) (colMin y p.1.1 p.1.2)
      with hf
    have hf0 : ∀ p y, 0 ≤ f p y := fun p y => by
      simp only [hf]; split_ifs <;> exact cJ_nonneg hA _ _
    have hfi : ∀ p, Integrable (fun y => f p y ^ q) P ∧ ∫ y, f p y ^ q ∂P ≤ Iq := by
      rintro ⟨⟨ℓ, u⟩, b⟩
      cases b
      · exact cq ℓ u
      · exact rq ℓ u
    have hpm : ∀ y : Fin k × Fin n × Fin n → ℝ, (R1 s A (n-1) y / n) ^ q
        ≤ (2 * k * n) ^ (q - 1) / n ^ q * ∑ p ∈ Y, f p y ^ q := by
      intro y
      rw [hbase, Real.div_rpow (sum_nonneg fun p _ => hf0 p y) hn'.le]
      have h1 := Real.rpow_sum_le_const_mul_sum_rpow Y (fun p => f p y) hq
      simp only [abs_of_nonneg (hf0 _ y)] at h1
      rw [hYc] at h1
      calc _ ≤ ((2 * k * n) ^ (q - 1) * ∑ p ∈ Y, f p y ^ q) / n ^ q := by gcongr
        _ = _ := by ring
    have hI : Integrable (fun y => (2 * k * n) ^ (q - 1) / (n:ℝ) ^ q * ∑ p ∈ Y, f p y ^ q) P :=
      (integrable_finsetSum _ fun p _ => (hfi p).1).const_mul _
    have hR1m : Measurable fun y : Fin k × Fin n × Fin n → ℝ => (R1 s A (n-1) y / n) ^ q := by
      have h1 := fun ℓ u => measurable_rowMin (n := n) (k := k) ℓ u
      have h2 := fun ℓ u => measurable_colMin (n := n) (k := k) ℓ u
      unfold R1 cJ; fun_prop
    have hR10 : ∀ y : Fin k × Fin n × Fin n → ℝ, 0 ≤ R1 s A (n-1) y := fun y => by
      rw [hbase]; exact sum_nonneg fun p _ => hf0 p y
    have hR1i := hI.mono' hR1m.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (hR10 y) hn'.le) _)]; exact hpm y)
    refine ⟨hR1i, (integral_mono hR1i hI hpm).trans ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun p _ => (hfi p).1]
    have h3 : ∑ p ∈ Y, ∫ y, f p y ^ q ∂P ≤ 2 * k * n * Iq := by
      refine (sum_le_sum fun p _ => (hfi p).2).trans ?_
      rw [sum_const, nsmul_eq_mul, hYc]
    have h4 : (2 * k * n) ^ (q - 1) / (n:ℝ) ^ q * (2 * k * n * Iq) = (2 * k) ^ q * Iq := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hq0 : q ≠ 0 := (by linarith : (0:ℝ) < q).ne'
        simp [Real.zero_rpow hq0]
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      have h5 : (2 * k * (n:ℝ)) ^ (q - 1) * (2 * k * n) = (2 * k * n) ^ q := by
        rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
      rw [div_mul_eq_mul_div, ← mul_assoc, h5, Real.mul_rpow (by positivity) hn'.le]
      field_simp
    calc _ ≤ (2 * k * n) ^ (q - 1) / (n:ℝ) ^ q * (2 * k * n * Iq) := by gcongr
      _ = _ := h4
      _ ≤ _ := by have : 0 ≤ 2 * (k:ℝ) * I2 := by positivity
                  linarith

end Tours
