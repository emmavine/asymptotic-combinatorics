module

public import RuskeySavage.Foundations.Brouwer.Sperner

@[expose] public section

/-!
# Dominance relations for Scarf's lemma
-/

open Finset

noncomputable section

namespace RuskeySavage.Dominance

open Sperner

variable {α I Γ : Type} [DecidableEq α] [DecidableEq I] [LinearOrder Γ]
  (r : I → α → Γ)

def first (U : Finset α) (i : I) (y : α) : Prop := ∀ x ∈ U, r i y ≤ r i x

def face (U : Finset α) : Prop := ∀ y, ∃ i, first r U i y

def sole (U : Finset α) (i : I) (y : α) : Prop :=
  first r U i y ∧ ∀ j, first r U j y → j = i

def free (U : Finset α) (i : I) : Prop :=
  ∀ x ∈ U, ∃ j, j ≠ i ∧ first r U j x

def leader (U : Finset α) (i : I) (p : α) : Prop :=
  sole r U i p ∧ ∀ y, sole r U i y → r i y ≤ r i p

omit [DecidableEq α] [DecidableEq I] in
lemma mono (U V : Finset α) (h : U ⊆ V) (hv : face r V) : face r U := by
  intro y
  obtain ⟨i, hi⟩ := hv y
  exact ⟨i, fun x hx => hi x (h hx)⟩

omit [DecidableEq I] in
lemma first_insert {U : Finset α} {i : I} {x y : α} :
    first r (insert x U) i y ↔ r i y ≤ r i x ∧ first r U i y := by
  simp [first]

variable [Fintype I]

omit [DecidableEq I] in
lemma minima (hr : ∀ i, Function.Injective (r i)) {U : Finset α}
    (hu : face r U) (hne : U.Nonempty) :
    ∃ m : I → α, univ.image m = U ∧ ∀ i x, x ∈ U → (first r U i x ↔ m i = x) := by
  choose m hm hmin using fun i => U.exists_min_image (r i) hne
  have he (i x) (hx : x ∈ U) : first r U i x ↔ m i = x := by
    refine ⟨fun h => hr i (le_antisymm (hmin i x hx) (h _ (hm i))), ?_⟩
    rintro rfl
    exact hmin i
  refine ⟨m, ?_, he⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hm i
  · intro hx
    obtain ⟨i, hi⟩ := hu x
    exact mem_image.mpr ⟨i, mem_univ _, (he _ _ hx).mp hi⟩

omit [DecidableEq I] in
lemma full_sole (hr : ∀ i, Function.Injective (r i)) {U : Finset α}
    (hu : face r U) (hc : U.card = Fintype.card I) {p : α} (hp : p ∈ U) :
    ∃ i, sole r U i p := by
  obtain ⟨m, hm, he⟩ := minima r hr hu ⟨p, hp⟩
  have hi : Set.InjOn m ↑(univ : Finset I) := card_image_iff.mp (by rw [hm, card_univ, hc])
  obtain ⟨i, hi'⟩ := hu p
  exact ⟨i, hi', fun j hj => hi (mem_univ j) (mem_univ i)
    (((he j _ hp).mp hj).trans ((he i _ hp).mp hi').symm)⟩

open Classical in
lemma two_free (hr : ∀ i, Function.Injective (r i)) {U : Finset α}
    (hu : face r U) (hne : U.Nonempty) (hc : U.card + 1 = Fintype.card I) :
    #{i | free r U i} = 2 := by
  obtain ⟨m, hm, he⟩ := minima r hr hu hne
  have heq : univ.filter (free r U) = univ.filter fun i => (univ.erase i).image m = U := by
    ext i
    rw [mem_filter, mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · refine Subset.antisymm ((image_subset_image (erase_subset i _)).trans hm.subset) ?_
      intro x hx
      obtain ⟨j, hj, hj'⟩ := h x hx
      exact mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, (he _ _ hx).mp hj'⟩
    · intro x hx
      obtain ⟨j, hj, he'⟩ := mem_image.mp (h.symm ▸ hx)
      exact ⟨j, (mem_erase.mp hj).1, (he _ _ hx).mpr he'⟩
  rw [heq]
  exact two_erasures (by rw [card_univ, hc]) hm

variable [Fintype α]

omit [DecidableEq I] in
lemma extension_leader (hr : ∀ i, Function.Injective (r i)) {U : Finset α}
    (hc : U.card + 1 = Fintype.card I) {p : α} (hp : p ∈ extensions (face r) U) :
    ∃ i, free r U i ∧ leader r U i p := by
  obtain ⟨hn, hu⟩ := mem_extensions.mp hp
  have hc' : #(insert p U) = Fintype.card I := by rw [card_insert_of_notMem hn, hc]
  obtain ⟨i, hi, hh⟩ := full_sole r hr hu hc' (mem_insert_self _ _)
  have hs : sole r U i p := ⟨((first_insert r).mp hi).2, fun j hj =>
    hh j ((first_insert r).mpr ⟨le_rfl, hj⟩)⟩
  refine ⟨i, ?_, hs, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := hu x
    refine ⟨j, ?_, ((first_insert r).mp hj).2⟩
    rintro rfl
    have he := hr j (le_antisymm (hi x (mem_insert_of_mem hx)) (hj _ (mem_insert_self _ _)))
    exact hn (he.symm ▸ hx)
  · intro y hy
    obtain ⟨j, hj⟩ := hu y
    obtain ⟨h, h'⟩ := (first_insert r).mp hj
    rwa [hy.2 j h'] at h

omit [DecidableEq I] [Fintype I] [Fintype α] in
lemma leader_extension {U : Finset α} (hu : face r U)
    {i : I} (hf : free r U i) {p : α} (hp : leader r U i p) :
    p ∉ U ∧ face r (insert p U) := by
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ := hf _ h
    exact hj (hp.1.2 _ hj')
  · intro y
    by_cases h : sole r U i y
    · exact ⟨i, (first_insert r).mpr ⟨hp.2 y h, h.1⟩⟩
    have he : ∃ j, j ≠ i ∧ first r U j y := by
      by_contra! h'
      obtain ⟨j, hj⟩ := hu y
      have hji : j = i := by_contra fun hn => h' j hn hj
      exact h ⟨hji ▸ hj, fun k hk => by_contra fun hn => h' k hn hk⟩
    obtain ⟨j, hj, hy⟩ := he
    refine ⟨j, (first_insert r).mpr ⟨?_, hy⟩⟩
    by_contra! hlt
    exact hj (hp.1.2 j fun x hx => hlt.le.trans (hy x hx))

omit [DecidableEq I] in
lemma two_extensions (hr : ∀ i, Function.Injective (r i)) {U : Finset α}
    (hu : face r U) (hne : U.Nonempty) (hc : U.card + 1 = Fintype.card I)
    (hex : ∀ i, ∃ y, sole r U i y) : (extensions (face r) U).card = 2 := by
  classical
  have hm (i : I) : ∃ p, leader r U i p := by
    let V := univ.filter (sole r U i)
    obtain ⟨y, hy⟩ := hex i
    have hv : V.Nonempty := ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
    obtain ⟨p, hp, h⟩ := V.exists_max_image (r i) hv
    exact ⟨p, (mem_filter.mp hp).2, fun z hz => h z (mem_filter.mpr ⟨mem_univ _, hz⟩)⟩
  choose p hp using hm
  have hi : Function.Injective p := by
    intro i j h
    apply (hp j).1.2
    rw [← h]
    exact (hp i).1.1
  have he : extensions (face r) U = (univ.filter (free r U)).image p := by
    ext y
    rw [mem_image]
    constructor
    · intro hy
      obtain ⟨i, hf, hl⟩ := extension_leader r hr hc hy
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hf⟩,
        hr i (le_antisymm (hl.2 _ (hp i).1) ((hp i).2 _ hl.1))⟩
    · rintro ⟨i, h, rfl⟩
      exact mem_extensions.mpr (leader_extension r hu (mem_filter.mp h).2 (hp i))
  rw [he, card_image_of_injective _ hi]
  exact two_free r hr hu hne hc

end RuskeySavage.Dominance
