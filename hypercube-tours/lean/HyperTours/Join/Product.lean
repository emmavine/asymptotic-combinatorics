module

public import HyperTours.Layers

/-!
# Events of a finite product depending on disjoint sets of coordinates
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace HyperTours
namespace Join

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X]
  {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] in
/-- An event which only depends on the coordinates in `S` is read on these coordinates. -/
lemma eq_preimage_restrict [Nonempty X] {S : Finset ι} {A : Set (ι → X)} (hA : MeasurableSet A)
    (dep : ∀ x y, (∀ i ∈ S, x i = y i) → (x ∈ A ↔ y ∈ A)) :
    ∃ B : Set (S → X), MeasurableSet B ∧ A = (fun x (i : S) => x i) ⁻¹' B := by
  classical
  obtain ⟨x0⟩ : Nonempty X := inferInstance
  set ext : (S → X) → (ι → X) := fun z i => if h : i ∈ S then z ⟨i, h⟩ else x0 with hext
  have hm : Measurable ext := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ S
    · simp only [hext, dif_pos h]; exact measurable_pi_apply _
    · simp only [hext, dif_neg h]; exact measurable_const
  refine ⟨ext ⁻¹' A, hm hA, ?_⟩
  ext x
  exact dep _ _ fun i hi => by simp [hext, hi]

/-- Events depending on disjoint sets of coordinates are independent. -/
lemma pi_real_biInter [Nonempty X] {κ : Type*} [DecidableEq κ] (K : Finset κ)
    (S : κ → Finset ι) (A : κ → Set (ι → X)) (hd : (K : Set κ).PairwiseDisjoint S)
    (hA : ∀ k ∈ K, MeasurableSet (A k))
    (dep : ∀ k ∈ K, ∀ x y, (∀ i ∈ S k, x i = y i) → (x ∈ A k ↔ y ∈ A k)) :
    (Measure.pi μ).real (⋂ k ∈ K, A k) = ∏ k ∈ K, (Measure.pi μ).real (A k) := by
  induction K using Finset.induction with
  | empty => simp
  | insert k0 K hk ih =>
    have hd' : (K : Set κ).PairwiseDisjoint S := hd.subset (by simp)
    have ih' := ih hd' (fun k h => hA k (mem_insert_of_mem h))
      (fun k h => dep k (mem_insert_of_mem h))
    set U := K.biUnion S with hU
    have hdis : Disjoint (S k0) U := by
      rw [hU, disjoint_biUnion_right]
      intro k h
      exact hd (mem_insert_self _ _) (mem_insert_of_mem h) fun e => hk (e ▸ h)
    have hrest : MeasurableSet (⋂ k ∈ K, A k) :=
      K.measurableSet_biInter fun k h => hA k (mem_insert_of_mem h)
    obtain ⟨B1, hB1, e1⟩ := eq_preimage_restrict (hA k0 (mem_insert_self _ _))
      (dep k0 (mem_insert_self _ _))
    obtain ⟨B2, hB2, e2⟩ := eq_preimage_restrict (S := U) hrest (fun x y h => by
      simp only [Set.mem_iInter]
      refine forall₂_congr fun k hkK => ?_
      exact dep k (mem_insert_of_mem hkK) x y fun i hi => h i (mem_biUnion.2 ⟨k, hkK, hi⟩))
    have hi := (iIndepFun_pi (μ := μ) (X := fun _ (x : X) => x)
      (fun _ => aemeasurable_id)).indepFun_finset (S k0) U hdis (fun i => measurable_pi_apply i)
    have key := hi.measure_inter_preimage_eq_mul B1 B2 hB1 hB2
    rw [← e1, ← e2] at key
    rw [set_biInter_insert, prod_insert hk, ← ih']
    simp only [measureReal_def, key, ENNReal.toReal_mul]

end Join
end HyperTours
