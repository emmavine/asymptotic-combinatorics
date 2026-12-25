module

public import HyperTours.Join.Product

/-!
# Resampling a set of coordinates of a product
-/

@[expose] public section

open MeasureTheory Finset

namespace HyperTours
namespace Join

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

lemma mp_merge (T : Finset ι) :
    MeasurePreserving (fun q : (ι → X) × (ι → X) => T.piecewise q.2 q.1)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  have hm : Measurable fun q : (ι → X) × (ι → X) => T.piecewise q.2 q.1 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ T
    · simp only [piecewise_eq_of_mem _ _ _ h]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp only [piecewise_eq_of_notMem _ _ _ h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun q : (ι → X) × (ι → X) => T.piecewise q.2 q.1) ⁻¹' Set.univ.pi s
      = (Set.univ.pi fun i => if i ∈ T then Set.univ else s i) ×ˢ
        (Set.univ.pi fun i => if i ∈ T then s i else Set.univ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor <;> intro i <;> specialize h i <;> by_cases hi : i ∈ T
      · simp [hi]
      · rw [piecewise_eq_of_notMem _ _ _ hi] at h; simpa [hi] using h
      · rw [piecewise_eq_of_mem _ _ _ hi] at h; simpa [hi] using h
      · simp [hi]
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ T
      · rw [piecewise_eq_of_mem _ _ _ hi]; simpa [hi] using h2 i
      · rw [piecewise_eq_of_notMem _ _ _ hi]; simpa [hi] using h1 i
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- If `B` does not depend on the coordinates in `T`, and `E` has probability at least `c` after
resampling these coordinates from any point of `B`, then `P(B ∩ E) ≥ c P(B)`. -/
lemma resample_le (T : Finset ι) {B E : Set (ι → X)} (hB : MeasurableSet B) (hE : MeasurableSet E)
    (dep : ∀ x z, T.piecewise z x ∈ B ↔ x ∈ B) {c : ℝ}
    (h : ∀ x ∈ B, c ≤ (Measure.pi fun _ => μ).real {z | T.piecewise z x ∈ E}) :
    c * (Measure.pi fun _ => μ).real B ≤ (Measure.pi fun _ => μ).real (B ∩ E) := by
  set ν := Measure.pi fun _ : ι => μ with hν
  have mp := mp_merge μ T
  have hBE := hB.inter hE
  have e1 : ν.real (B ∩ E) = ∫ q, (B ∩ E).indicator (fun _ => (1:ℝ)) (T.piecewise q.2 q.1)
      ∂ν.prod ν := by
    rw [← integral_indicator_one hBE]
    conv_lhs => rw [hν, ← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable]
    · rfl
    · exact (stronglyMeasurable_const.indicator hBE).aestronglyMeasurable
  have hi : Integrable (fun q : (ι → X) × (ι → X) =>
      (B ∩ E).indicator (fun _ => (1:ℝ)) (T.piecewise q.2 q.1)) (ν.prod ν) := by
    refine Integrable.of_bound ((stronglyMeasurable_const.indicator hBE).comp_measurable
      mp.measurable).aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
    exact (norm_indicator_le_norm_self _ _).trans_eq norm_one
  rw [e1, integral_prod _ hi]
  have low : ∀ x, B.indicator (fun _ => c) x
      ≤ ∫ z, (B ∩ E).indicator (fun _ => (1:ℝ)) (T.piecewise z x) ∂ν := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have hmz : Measurable fun z => T.piecewise z x :=
        mp.measurable.comp (measurable_const.prodMk measurable_id)
      have e2 : (fun z => (B ∩ E).indicator (fun _ => (1:ℝ)) (T.piecewise z x))
          = {z | T.piecewise z x ∈ E}.indicator 1 := by
        funext z
        have hb := (dep x z).2 hx
        by_cases hz : T.piecewise z x ∈ E
        · rw [Set.indicator_of_mem (show T.piecewise z x ∈ B ∩ E from ⟨hb, hz⟩),
            Set.indicator_of_mem (show z ∈ {z | T.piecewise z x ∈ E} from hz), Pi.one_apply]
        · rw [Set.indicator_of_notMem (show T.piecewise z x ∉ B ∩ E from fun h => hz h.2),
            Set.indicator_of_notMem (show z ∉ {z | T.piecewise z x ∈ E} from hz)]
      rw [e2, integral_indicator_one (show MeasurableSet {z | T.piecewise z x ∈ E} from hmz hE)]
      exact h x hx
    · rw [Set.indicator_of_notMem hx]
      exact integral_nonneg fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have := integral_mono ((integrable_const c).indicator hB) hi.integral_prod_left low
  rwa [integral_indicator_const c hB, smul_eq_mul, mul_comm] at this

/-- Reading the coordinates along an injective map preserves a product of identical laws. -/
lemma mp_comp {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun x : ι → X => fun k => x (f k))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have hm : Measurable fun x : ι → X => fun k => x (f k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  set t : ι → Set X := fun i => ⋂ k ∈ univ.filter (fun k => f k = i), s k with ht
  have e : (fun x : ι → X => fun k => x (f k)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, ht, Set.mem_iInter, mem_filter, mem_univ,
      true_and]
    exact ⟨fun h i k hk => hk ▸ h k, fun h k => h (f k) k rfl⟩
  have t1 : ∀ k, t (f k) = s k := by
    intro k
    have : univ.filter (fun k' => f k' = f k) = {k} := by
      ext k'; simp [hf.eq_iff]
    simp only [ht, this, set_biInter_singleton]
  have t2 : ∀ i ∈ (univ : Finset ι), i ∉ univ.image f → μ (t i) = 1 := by
    intro i _ hi
    have h0 : ∀ k, f k ≠ i := fun k h => hi (mem_image.2 ⟨k, mem_univ _, h⟩)
    simp [ht, h0]
  rw [e, Measure.pi_pi, ← prod_subset (subset_univ (univ.image f)) t2, prod_image hf.injOn]
  exact prod_congr rfl fun k _ => by rw [t1]

end Join
end HyperTours
