module

public import NearTransversals.SingleArray
public import NearTransversals.RowKinds
public import NearTransversals.Orderings

@[expose] public section

/-! Collapsing the active places of a row into a single alphabet. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Reveal

abbrev Key (n : ℕ) := Unit × Fin n
variable {n : ℕ} {S : Places} {v : Box n} {E : System n}

def tag (x : Fin n) : Key n := ((),x)

def label (s : Finset (Fin n)) := s.image tag

def letters (S : Places) (v : Box n) := label (S.image v)

theorem tag_injective : Function.Injective (tag (n := n)) :=
  fun _ _ h => congrArg Prod.snd h

theorem label_injective : Function.Injective (label (n := n)) :=
  image_injective tag_injective

@[simp] theorem label_card (s : Finset (Fin n)) : (label s).card = s.card :=
  card_image_of_injective _ tag_injective

@[simp] theorem mem_letters {x : Fin n} :
    ((),x) ∈ letters S v ↔ ∃ i ∈ S, v i = x := by simp [letters,label,tag]

theorem letters_card (S : Places) (v : Box n) : (letters S v).card = (S.image v).card :=
  label_card _

theorem letters_nonempty (hs : S.Nonempty) (v : Box n) : (letters S v).Nonempty :=
  (hs.image v).image tag

theorem letters_constant (hs : S.Nonempty) {x : Fin n} (he : ∀ i ∈ S, v i = x) :
    letters S v = {((),x)} := by
  ext p
  obtain ⟨⟨⟩,y⟩ := p
  simp only [mem_letters,mem_singleton,Prod.mk.injEq,eq_self_iff_true,true_and]
  constructor
  · rintro ⟨i,hi,hy⟩
    exact hy.symm.trans (he i hi)
  · rintro rfl
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,hi,he i hi⟩

theorem unordered_three (v : Box n) : unordered v = {v 0,v 1,v 2} := by
  ext x
  simp [unordered,Fin.exists_fin_succ,eq_comm]

theorem full_letters (v : Box n) : letters univ v = label (unordered v) := rfl

theorem single_active (E : System n) (hv : probability (incidence E) v ≠ 0) :
    (∀ i, v i = v 0) ∨ unordered v ∈ E := by
  rw [probability,raw,incidence] at hv
  split at hv
  · rcases ‹(_ ∧ _) ∨ _› with ⟨h0,h1⟩ | he
    · left
      intro i
      fin_cases i
      · rfl
      · exact h0.symm
      · exact (h0.trans h1).symm
    · right; rwa [unordered_three]
  · simp at hv

theorem triple_shape (hE : IsSteiner E) (hv : probability (incidence E) v ≠ 0) :
    Shape 3 (letters univ v) := by
  refine ⟨by decide,le_rfl,?_⟩
  rcases single_active E hv with hh | hh
  · right
    rw [letters_constant univ_nonempty (fun i _ => hh i)]
    exact ⟨by decide,card_singleton _⟩
  · left; rw [full_letters,label_card,hE.1 _ hh]

theorem small_shape (hs : S.Nonempty) (hc : S.card ≤ 2) (v : Box n) :
    Shape S.card (letters S v) := by
  have hh : 0 < (letters S v).card := card_pos.mpr (letters_nonempty hs v)
  have he : (letters S v).card ≤ S.card := by rw [letters_card]; exact card_image_le
  refine ⟨card_pos.mpr hs,by omega,?_⟩
  unfold Repeated
  omega

end

end NearTransversals.OneBlock
