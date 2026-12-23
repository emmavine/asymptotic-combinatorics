module

public import Mathlib

@[expose] public section

/-!
# A parity argument for Sperner's lemma
-/

open Finset

noncomputable section

namespace RuskeySavage.Sperner

variable {α β : Type} [DecidableEq α] [DecidableEq β]

lemma erase_image {U : Finset α} {f : α → β} {a b : α}
    (hb : b ∈ U) (hne : a ≠ b) (he : f a = f b) :
    (U.erase a).image f = U.image f := by
  refine Subset.antisymm (image_subset_image (erase_subset _ _)) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  by_cases h : x = a
  · subst x
    exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hne.symm, hb⟩, he.symm⟩
  · exact mem_image_of_mem _ (mem_erase.mpr ⟨h, hx⟩)

theorem two_erasures {U : Finset α} {f : α → β} {V : Finset β}
    (hc : U.card = V.card + 1) (hi : U.image f = V) :
    #(U.filter fun x => (U.erase x).image f = V) = 2 := by
  have hn : ¬Set.InjOn f (↑U : Set α) := by
    intro h
    have := card_image_of_injOn h
    rw [hi, hc] at this
    omega
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨a, ha, b, hb, he, hne⟩ := hn
  have h1 := (erase_image hb hne he).trans hi
  have h2 := (erase_image ha hne.symm he.symm).trans hi
  refine card_eq_two.mpr ⟨a, b, hne, ?_⟩
  ext x
  rw [mem_insert, mem_singleton, mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    by_contra! hne'
    have h' : Set.InjOn f ↑(U.erase x) := by
      rw [← card_image_iff, h, card_erase_of_mem hx, hc, Nat.add_sub_cancel]
    exact hne (h' (mem_erase.mpr ⟨hne'.1.symm, ha⟩) (mem_erase.mpr ⟨hne'.2.symm, hb⟩) he)
  · rintro (rfl | rfl) <;> first | exact ⟨ha, h1⟩ | exact ⟨hb, h2⟩

variable [Fintype α] [Fintype β]

open Classical in
def extensions (D : Finset α → Prop) (U : Finset α) :=
  univ.filter (fun x => x ∉ U ∧ D (insert x U))

@[simp] lemma mem_extensions {D : Finset α → Prop} {U : Finset α} {x : α} :
    x ∈ extensions D U ↔ x ∉ U ∧ D (insert x U) := by
  classical
  simp [extensions]

variable (D : Finset α → Prop) (col : α → β) (c : β)

def ridge (R : Finset α) : Prop :=
  D R ∧ R.card + 1 = Fintype.card β ∧ R.image col = univ.erase c

open Classical in
def incident (R U : Finset α) : Prop :=
  ridge D col c R ∧ D U ∧ ∃ x ∉ R, insert x R = U

open Classical in
lemma erase_card (hD : ∀ U V, U ⊆ V → D V → D U)
    (hn : ∀ U, D U → U.card = Fintype.card β → U.image col ≠ univ) (U : Finset α) :
    (#{R | incident D col c R U} : ZMod 2) = 0 := by
  classical
  let F := univ.filter fun R => incident D col c R U
  change (F.card : ZMod 2) = 0
  rcases F.eq_empty_or_nonempty with hf | ⟨R, hr⟩
  · simp [hf]
  obtain ⟨⟨_, hrc, hrcol⟩, hu, x, hx, he⟩ := (mem_filter.mp hr).2
  have huc : U.card = Fintype.card β := by rw [← he, card_insert_of_notMem hx, hrc]
  have hcol : U.image col = univ.erase c := by
    have hne : col x ≠ c := by
      intro hx'
      apply hn U hu huc
      rw [← he, image_insert, hrcol, hx', insert_erase (mem_univ c)]
    rw [← he, image_insert, hrcol, insert_eq_of_mem (by simp [hne])]
  let A := U.filter fun a => (U.erase a).image col = univ.erase c
  have hA : A.card = 2 := by
    refine two_erasures ?_ hcol
    rw [card_erase_of_mem (mem_univ c), card_univ, huc]
    have := Fintype.card_pos_iff.mpr (show Nonempty β from ⟨c⟩)
    omega
  have hF : F = A.image U.erase := by
    ext V
    rw [mem_image]
    constructor
    · intro hv
      obtain ⟨⟨_, _, hvc⟩, _, y, hy, hvy⟩ := (mem_filter.mp hv).2
      have hyu : y ∈ U := by rw [← hvy]; exact mem_insert_self _ _
      have hev : U.erase y = V := by rw [← hvy, erase_insert hy]
      exact ⟨y, mem_filter.mpr ⟨hyu, by rwa [hev]⟩, hev⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hyu, hcol'⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_univ _, ⟨hD _ _ (erase_subset _ _) hu, ?_, hcol'⟩, hu,
        y, notMem_erase _ _, insert_erase hyu⟩
      rw [card_erase_of_mem hyu, ← huc, Nat.sub_add_cancel (card_pos.mpr ⟨_, hyu⟩)]
  have hi : Set.InjOn U.erase (A : Set α) := by
    intro a ha b _ hab
    by_contra hne
    have h : a ∈ U.erase b := mem_erase.mpr ⟨hne, (mem_filter.mp ha).1⟩
    rw [← hab] at h
    exact notMem_erase _ _ h
  rw [hF, card_image_of_injOn hi, hA]
  exact CharP.cast_eq_zero _ 2

open Classical in
lemma insert_card {R : Finset α} (hr : ridge D col c R) :
    #{U | incident D col c R U} = (extensions D R).card := by
  have he : univ.filter (incident D col c R) = (extensions D R).image (fun x => insert x R) := by
    ext U
    simp only [mem_filter, mem_univ, true_and, incident, hr, mem_image, mem_extensions]
    constructor
    · rintro ⟨hu, x, hx, rfl⟩
      exact ⟨x, ⟨hx, hu⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hu⟩, rfl⟩
      exact ⟨hu, x, hx, rfl⟩
  rw [he]
  exact card_image_iff.mpr fun _ h _ _ => (insert_inj (mem_extensions.mp h).1).mp

/-- **Parity argument of Sperner's lemma.** -/
theorem parity (hD : ∀ U V, U ⊆ V → D V → D U) (B : Finset α)
    (hb : ridge D col c B) (h1 : (extensions D B).card = 1)
    (h2 : ∀ R, ridge D col c R → R ≠ B → (extensions D R).card = 2) :
    ∃ U, D U ∧ U.card = Fintype.card β ∧ U.image col = univ := by
  classical
  by_contra! hn
  have he (R : Finset α) :
      ∑ U, (if incident D col c R U then (1:ZMod 2) else 0) = if R = B then 1 else 0 := by
    by_cases hr : ridge D col c R
    · rw [sum_boole, insert_card D col c hr]
      by_cases hrb : R = B
      · subst R
        simp [h1]
      · rw [h2 R hr hrb, ite_eq_right hrb]
        exact CharP.cast_eq_zero _ 2
    · have hne : R ≠ B := by rintro rfl; contradiction
      simp [incident, hr, hne]
  have hz (U : Finset α) :
      ∑ R, (if incident D col c R U then (1:ZMod 2) else 0) = 0 := by
    rw [sum_boole]
    exact erase_card D col c hD hn U
  have h := sum_congr (s₁ := univ) rfl (fun R _ => he R)
  rw [sum_comm] at h
  simp only [hz, sum_const_zero, sum_ite_eq', mem_univ, ite_true] at h
  exact zero_ne_one h

end RuskeySavage.Sperner
