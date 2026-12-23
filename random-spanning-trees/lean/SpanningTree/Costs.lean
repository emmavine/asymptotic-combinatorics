module

public import SpanningTree.Kruskal
public import SpanningTree.Bernoulli

/-!
# Uniform costs and Bernoulli edges
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace SpanningTree

variable {E : Type*} [Fintype E]

/-- Independent costs, uniform on `[0,1]`. -/
noncomputable def unif (E : Type*) [Fintype E] : Measure (E → ℝ) :=
  Measure.pi fun _ => volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

instance : IsProbabilityMeasure (unif E) := by unfold unif; infer_instance

lemma lev_eq_iff (c : E → ℝ) (t : ℝ) (S : Finset E) :
    lev c t = S ↔ ∀ e, if e ∈ S then c e ≤ t else t < c e := by
  constructor
  · rintro rfl e
    by_cases h : c e ≤ t
    · simp [lev, h]
    · simp only [lev, Finset.mem_filter, Finset.mem_univ, true_and, h, if_false]; exact not_le.1 h
  · intro h; ext e
    have := h e
    by_cases he : e ∈ S
    · simpa [lev, he] using this
    · simpa [lev, he] using this

lemma measurable_lev (Φ : Finset E → ℝ) :
    Measurable fun q : (E → ℝ) × ℝ => Φ (lev q.1 q.2) := by
  have h1 : (fun q : (E → ℝ) × ℝ => Φ (lev q.1 q.2))
      = fun q => ∑ S : Finset E, if lev q.1 q.2 = S then Φ S else 0 := by
    funext q; simp
  rw [h1]
  refine Finset.measurable_fun_sum _ fun S _ => Measurable.ite ?_ measurable_const measurable_const
  have h2 : {q : (E → ℝ) × ℝ | lev q.1 q.2 = S}
      = ⋂ e, {q : (E → ℝ) × ℝ | if e ∈ S then q.1 e ≤ q.2 else q.2 < q.1 e} := by
    ext q; simp only [mem_setOf_eq, lev_eq_iff, mem_iInter]
  rw [h2]
  refine MeasurableSet.iInter fun e => ?_
  have m1 : Measurable fun q : (E → ℝ) × ℝ => q.1 e := (measurable_pi_apply e).comp measurable_fst
  by_cases he : e ∈ S
  · simp only [he, if_true]; exact measurableSet_le m1 measurable_snd
  · simp only [he, if_false]; exact measurableSet_lt measurable_snd m1

lemma bounded_lev (Φ : Finset E → ℝ) : ∃ C, ∀ S, ‖Φ S‖ ≤ C := by
  obtain ⟨S, hS⟩ := Finite.exists_max fun S => ‖Φ S‖
  exact ⟨_, hS⟩

lemma unif_lev {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (S : Finset E) :
    (unif E).real {c | lev c t = S} = wt Finset.univ t S := by
  have h2 : {c : E → ℝ | lev c t = S} = Set.pi univ fun e => if e ∈ S then Iic t else Ioi t := by
    ext c; simp only [mem_setOf_eq, lev_eq_iff, mem_pi, mem_univ, true_implies]
    refine forall_congr' fun e => ?_
    split_ifs <;> simp
  rw [h2, Measure.real, unif, Measure.pi_pi, ENNReal.toReal_prod, wt]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs
  · rw [Measure.restrict_apply measurableSet_Iic]
    have : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans h1⟩⟩
    rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  · rw [Measure.restrict_apply measurableSet_Ioi]
    have : Ioi t ∩ Icc (0 : ℝ) 1 = Ioc t 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0.trans h.1.le, h.2⟩⟩
    rw [this, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

lemma integral_lev (Φ : Finset E → ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ c, Φ (lev c t) ∂(unif E) = Ex t Φ := by
  have hms : ∀ S : Finset E, MeasurableSet {c : E → ℝ | lev c t = S} := by
    intro S
    have h2 : {c : E → ℝ | lev c t = S} = Set.pi univ fun e => if e ∈ S then Iic t else Ioi t := by
      ext c; simp only [mem_setOf_eq, lev_eq_iff, mem_pi, mem_univ, true_implies]
      refine forall_congr' fun e => ?_
      split_ifs <;> simp
    rw [h2]
    refine MeasurableSet.univ_pi fun e => ?_
    split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ioi
  have h2 : (fun c : E → ℝ => Φ (lev c t))
      = fun c => ∑ S : Finset E, {c : E → ℝ | lev c t = S}.indicator (fun _ => Φ S) c := by
    funext c; simp [Set.indicator]
  rw [h2, integral_finsetSum _ fun S _ => (integrable_const _).indicator (hms S)]
  unfold Ex
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_indicator_const _ (hms S), unif_lev h0 h1, smul_eq_mul]

lemma integrable_prod_lev (Φ : Finset E → ℝ) (a b : ℝ) :
    Integrable (fun q : (E → ℝ) × ℝ => Φ (lev q.1 q.2))
      ((unif E).prod (volume.restrict (Ioc a b))) := by
  obtain ⟨C, hC⟩ := bounded_lev Φ
  exact Integrable.of_bound (measurable_lev Φ).aestronglyMeasurable C (ae_of_all _ fun q => hC _)

/-- Exchange of the integrals over the costs and over the levels. -/
lemma integral_integral_lev (Φ : Finset E → ℝ) {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    ∫ c, (∫ t in a..b, Φ (lev c t)) ∂(unif E) = ∫ t in a..b, Ex t Φ := by
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [integral_integral_swap (integrable_prod_lev Φ a b)]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    integral_lev Φ (h0.trans ht.1.le) (ht.2.trans h1)

lemma continuous_Ex (Φ : Finset E → ℝ) : Continuous fun t => Ex t Φ :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Ex Φ t).continuousAt

namespace MGraph
variable {V : Type*} [Fintype V] {M : MGraph V E}

/-- The mean of the Kruskal cost. -/
lemma integral_L (M : MGraph V E) :
    ∫ c, M.L c ∂(unif E) = ∫ t in (0 : ℝ)..1, Ex t fun S => (M.cc S : ℝ) - 1 :=
  integral_integral_lev (fun S => (M.cc S : ℝ) - 1) le_rfl zero_le_one le_rfl

end MGraph
end SpanningTree
