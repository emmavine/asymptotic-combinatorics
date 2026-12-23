module

public import Audit.Statement
public import RandomAssignment

/-!
# The definitions are not degenerate

* `expMeasure 1` is a probability measure with mean `1` and tail `P(X > t) = exp (-t)`;
* for all `d ≤ n` there is a `d`-regular graph, so the statements are not empty;
* for `d ≥ 1` a `d`-regular graph has a perfect matching, so `minCost` is not the default value `0`;
* `err` is measurable and belongs to every `L^p`, `p < ∞`, and the deviation event is measurable: no norm, integral or
  probability of the statements takes a value by convention;
* values of `E C(K_{n,n})` for `n = 1, 2, 3`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace AssignmentStatement

variable {n : ℕ}

instance : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure (costLaw n) := by unfold costLaw; infer_instance

/-! ## The law of one cost -/

/-- `P(X > t) = exp (-t)` for `t ≥ 0`. -/
lemma expMeasure_tail {t : ℝ} (ht : 0 ≤ t) : (expMeasure 1).real (Set.Ioi t) = Real.exp (-t) := by
  have h : (expMeasure 1).real (Set.Iic t) = 1 - Real.exp (-t) := by
    rw [← cdf_eq_real, cdf_expMeasure_eq one_pos, if_pos ht, one_mul]
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, h]
  ring

/-- The exponential moments of one cost. -/
lemma integrable_exp_mul_cost {a : ℝ} (ha : a < 1) :
    Integrable (fun x : ℝ => Real.exp (a * x)) (expMeasure 1) := by
  unfold expMeasure gammaMeasure
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [integrable_withDensity_iff hm (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have h : (fun x : ℝ => Real.exp (a * x) * (gammaPDF 1 1 x).toReal)
      = (Set.Ici 0).indicator fun x => Real.exp ((a - 1) * x) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hx), gammaPDF_of_nonneg hx,
        ENNReal.toReal_ofReal (by simp [Real.Gamma_one, (Real.exp_pos _).le])]
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul]
      rw [← Real.exp_add]
      ring_nf
    · rw [Set.indicator_of_notMem (by simpa using hx), gammaPDF_of_neg (not_le.1 hx),
        ENNReal.toReal_zero, mul_zero]
  rw [h, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

lemma memLp_cost (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (fun x : ℝ => x) p (expMeasure 1) := by
  have h : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) (expMeasure 1)) := by
    refine mem_interior.2 ⟨Set.Ioo (-1) 1, fun a ha => ?_, isOpen_Ioo, by simp⟩
    exact integrable_exp_mul_cost ha.2
  have := memLp_of_mem_interior_integrableExpSet h p.toNNReal
  rwa [ENNReal.coe_toNNReal hp] at this

/-- The mean of one cost is `1`. -/
lemma integral_cost : ∫ x, x ∂expMeasure 1 = 1 := by
  unfold expMeasure gammaMeasure
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have h : (fun x : ℝ => (gammaPDF 1 1 x).toReal • x)
      = (Set.Ici 0).indicator fun x => Real.exp (-x) * x ^ ((2 : ℝ) - 1) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hx), gammaPDF_of_nonneg hx,
        ENNReal.toReal_ofReal (by simp [Real.Gamma_one, (Real.exp_pos _).le])]
      norm_num [Real.Gamma_one, Real.rpow_one]
    · rw [Set.indicator_of_notMem (by simpa using hx), gammaPDF_of_neg (not_le.1 hx)]
      simp
  rw [h, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    ← Real.Gamma_eq_integral two_pos, Real.Gamma_two]

/-! ## The statements are not empty -/

/-- The circulant graph: `i` is joined to `i, i + 1, ..., i + d - 1` modulo `n`. -/
lemma exists_isRegular {d : ℕ} (h : d ≤ n) : ∃ E : Finset (Fin n × Fin n), IsRegular d E := by
  refine ⟨({e | ((e.2 - e.1 : Fin n) : ℕ) < d} : Finset (Fin n × Fin n)), fun i => ?_, fun j => ?_⟩
  all_goals
    haveI : NeZero n := ⟨by rintro rfl; first | exact i.elim0 | exact j.elim0⟩
    have hd : #{k : Fin n | (k : ℕ) < d} = d := by
      rw [show ({k : Fin n | (k : ℕ) < d} : Finset (Fin n)) = (range d).attachFin
          (fun m hm => (mem_range.1 hm).trans_le h) by ext k; simp,
        card_attachFin, card_range]
    refine Eq.trans ?_ hd
  · exact card_bijective (fun k => k - i) (Equiv.subRight i).bijective (by simp)
  · exact card_bijective (fun k => j - k) (Equiv.subLeft j).bijective (by simp)

/-- A regular graph of positive degree has a perfect matching. -/
lemma perfectMatchings_nonempty {d : ℕ} {E : Finset (Fin n × Fin n)} (hd : 0 < d) (hE : IsRegular d E) :
    (perfectMatchings E).Nonempty :=
  RandomAssignment.perfectMatchings_nonempty hd hE

/-! ## Measurability and integrability -/

lemma measurable_minCost (E : Finset (Fin n × Fin n)) : Measurable (minCost E) :=
  RandomAssignment.measurable_minCost E

lemma measurable_err (d : ℕ) (E : Finset (Fin n × Fin n)) : Measurable (err d E) :=
  ((measurable_minCost E).const_mul _).sub_const _

lemma measurableSet_deviation (d : ℕ) (E : Finset (Fin n × Fin n)) (ε : ℝ) :
    MeasurableSet {w | ε < |err d E w|} :=
  measurableSet_lt measurable_const (measurable_err d E).abs

lemma abs_minCost_le (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) : |minCost E w| ≤ ∑ e, |w e| := by
  unfold minCost
  split_ifs with h
  · obtain ⟨σ, -, hσ⟩ := exists_mem_eq_inf' h fun σ => ∑ i, w (i, σ i)
    rw [hσ]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [Fintype.sum_prod_type fun e : Fin n × Fin n => |w e|]
    exact sum_le_sum fun i _ => single_le_sum (f := fun j => |w (i, j)|) (fun _ _ => abs_nonneg _) (mem_univ _)
  · rw [abs_zero]; exact sum_nonneg fun _ _ => abs_nonneg _

lemma memLp_minCost (E : Finset (Fin n × Fin n)) (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (minCost E) p (costLaw n) := by
  have h : MemLp (fun w : Fin n × Fin n → ℝ => ∑ e, |w e|) p (costLaw n) :=
    memLp_finsetSum _ fun e _ =>
      ((memLp_cost p hp).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n × Fin n => expMeasure 1) e)).abs
  refine h.of_le (measurable_minCost E).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ∑ e, |w e| from sum_nonneg fun _ _ => abs_nonneg _)]
  exact abs_minCost_le E w

lemma memLp_err (d : ℕ) (E : Finset (Fin n × Fin n)) (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (err d E) p (costLaw n) :=
  ((memLp_minCost E p hp).const_mul _).sub (memLp_const _)

lemma integrable_minCost (E : Finset (Fin n × Fin n)) : Integrable (minCost E) (costLaw n) :=
  memLp_one_iff_integrable.1 (memLp_minCost E 1 ENNReal.one_ne_top)

/-! ## Small cases -/

/-- `n = 1`: the only perfect matching is the single edge. -/
lemma minCost_one (w : Fin 1 × Fin 1 → ℝ) : minCost univ w = w (0, 0) :=
  RandomAssignment.minCost_one w

/-- `n = 2`: the cheaper of the two matchings. -/
lemma minCost_two (w : Fin 2 × Fin 2 → ℝ) :
    minCost univ w = min (w (0, 0) + w (1, 1)) (w (0, 1) + w (1, 0)) :=
  RandomAssignment.minCost_two w

lemma value_one : ∫ w, minCost (univ : Finset (Fin 1 × Fin 1)) w ∂costLaw 1 = 1 := by
  have h := RandomAssignment.expected_minCost_completeGraph 1
  norm_num [sum_range_succ] at h
  exact h

lemma value_two : ∫ w, minCost (univ : Finset (Fin 2 × Fin 2)) w ∂costLaw 2 = 5 / 4 := by
  have h := RandomAssignment.expected_minCost_completeGraph 2
  norm_num [sum_range_succ] at h
  exact h

lemma value_three : ∫ w, minCost (univ : Finset (Fin 3 × Fin 3)) w ∂costLaw 3 = 49 / 36 := by
  have h := RandomAssignment.expected_minCost_completeGraph 3
  norm_num [sum_range_succ] at h
  exact h

end AssignmentStatement
