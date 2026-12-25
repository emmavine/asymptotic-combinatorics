module

public import HyperTours.Layers

/-!
# Measurability of functions with finitely many values
-/

@[expose] public section

open MeasureTheory Finset

namespace HyperTours
namespace Join

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [Finite α]

/-- All fibres are measurable. -/
def FM (f : Ω → α) : Prop := ∀ a, MeasurableSet {x | f x = a}

lemma FM.set {f : Ω → α} (hf : FM f) (p : α → Prop) : MeasurableSet {x | p (f x)} := by
  have : {x | p (f x)} = ⋃ a ∈ {a | p a}, {x | f x = a} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun a _ => hf a

omit [Finite α] in
lemma FM.const (a : α) : FM (fun _ : Ω => a) := fun b => by
  by_cases h : a = b
  · simp [h]
  · simp [h]

/-- Substitution of a finitely valued quantity in a finitely valued function. -/
lemma FM.bind {f : Ω → α} (hf : FM f) {g : α → Ω → β} (hg : ∀ a, FM (g a)) :
    FM (fun x => g (f x) x) := by
  intro b
  have : {x | g (f x) x = b} = ⋃ a, {x | f x = a} ∩ {x | g a x = b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨a, ha, h⟩ => ha ▸ h⟩
  rw [this]
  exact MeasurableSet.iUnion fun a => (hf a).inter (hg a b)

lemma FM.comp {f : Ω → α} (hf : FM f) (g : α → β) : FM (fun x => g (f x)) :=
  fun b => hf.set fun a => g a = b

lemma FM.pair [Finite β] {f : Ω → α} {g : Ω → β} (hf : FM f) (hg : FM g) :
    FM (fun x => (f x, g x)) := fun p => by
  have : {x | (f x, g x) = p} = {x | f x = p.1} ∩ {x | g x = p.2} := by
    ext x; simp [Prod.ext_iff]
  rw [this]
  exact (hf _).inter (hg _)

omit [Finite α] in
lemma FM.pi {ι : Type*} [Finite ι] {f : ι → Ω → α} (hf : ∀ i, FM (f i)) :
    FM (fun x i => f i x) := fun g => by
  have : {x | (fun i => f i x) = g} = ⋂ i, {x | f i x = g i} := by
    ext x; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => hf i (g i)

lemma FM.finset {ι : Type*} [Finite ι] [DecidableEq ι] {f : Ω → Finset ι}
    (h : ∀ i, MeasurableSet {x | i ∈ f x}) : FM f := fun s => by
  have : {x | f x = s} = ⋂ i, {x | i ∈ f x ↔ i ∈ s} := by
    ext x; simp [Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ s
  · simpa only [hi, iff_true] using h i
  · simp only [hi, iff_false]
    exact (h i).compl

end Join
end HyperTours
