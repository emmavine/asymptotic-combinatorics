module

public import SteinerMatchings.Design.Integration
public import NearTransversals.Orderings

@[expose] public section

/-! Ordered rows, their unordered supports and the remaining free labels. -/

namespace SteinerMatchings.Design

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Function

variable {d n k h : ℕ} {E : System n}

variable {D : Finset (Fin n)} {v : Fin k → Word d n}

/-- Forgetting the order of blocks and the order within each block. -/
def family (v : Fin k → Word d n) : System n := unordered fun i => unordered (v i)

/-- The block slots form an injection into the available points. -/
def Available (D : Finset (Fin n)) (v : Fin k → Word d n) : Prop :=
  Injective (labels v) ∧ univ.image (labels v) ⊆ Dᶜ

theorem row_mem (v : Fin k → Word d n) (i : Fin k) : unordered (v i) ∈ family v :=
  mem_image_of_mem (fun j => unordered (v j)) (mem_univ i)

theorem point_mem (v : Fin k → Word d n) (i : Fin k) (a : Fin d) : v i a ∈ unordered (v i) :=
  mem_image_of_mem (v i) (mem_univ a)

theorem available_of_family (hE : IsDesign d E) (hv : family v ∈ matchings E D k) :
    Available D v := by
  obtain ⟨⟨hs, hc⟩, hD, hd⟩ := mem_matchings.mp hv
  have hi := (unordered_card (fun i => unordered (v i))).mp hc
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    change v i a = v j b at he
    have hij : i = j := by
      by_contra hne
      have hh := hd _ (row_mem v i) _ (row_mem v j) (fun h => hne (hi h))
      exact disjoint_left.mp hh (point_mem v i a) (he.symm ▸ point_mem v j b)
    subst j
    have hab := (unordered_card (v i)).mp (hE.1 _ (hs (row_mem v i)))
    exact Prod.ext rfl (hab he)
  · intro z hz
    obtain ⟨⟨i, a⟩, _, rfl⟩ := mem_image.mp hz
    exact mem_compl.mpr (disjoint_left.mp (hD _ (row_mem v i)) (point_mem v i a))

theorem family_of_available (hd : 0 < d) (hp : (∏ i, Laws.completion d E (v i)) ≠ 0)
    (hv : Available D v) : family v ∈ matchings E D k := by
  have he (i j : Fin k) (a b : Fin d) (h : v i a = v j b) : i = j :=
    congrArg Prod.fst (show (i, a) = (j, b) from hv.1 h)
  refine mem_matchings.mpr ⟨⟨?_, (unordered_card _).mpr ?_⟩, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hB
    have hi : Injective (v i) := fun a b hab =>
      congrArg Prod.snd (show (i, a) = (i, b) from hv.1 hab)
    by_contra h
    apply hp
    apply prod_eq_zero (mem_univ i)
    unfold unordered at h
    rw [Laws.completion, if_pos hi, if_neg h]
  · intro i j hij
    change unordered (v i) = unordered (v j) at hij
    let a : Fin d := ⟨0, hd⟩
    have hz : v i a ∈ unordered (v j) := hij ▸ point_mem v i a
    obtain ⟨b, _, hb⟩ := mem_image.mp hz
    exact he i j a b hb.symm
  · intro B hB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hB
    refine disjoint_left.mpr fun z hz => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hz
    exact mem_compl.mp (hv.2 (mem_image_of_mem (labels v) (mem_univ (i, a))))
  · intro B hB C hC hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hB
    obtain ⟨j, _, rfl⟩ := mem_image.mp hC
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨a, _, ha⟩ := mem_image.mp hz
    obtain ⟨b, _, hb⟩ := mem_image.mp hz'
    exact hne (congrArg (fun t => unordered (v t)) (he i j a b (ha.trans hb.symm)))

theorem joint_image (v : Fin k → Word d n) (u : Word h n) :
    univ.image (joint v u) = univ.image (labels v) ∪ unordered u := by
  ext z
  simp only [unordered, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨a | b, h⟩
    · exact Or.inl ⟨a, h⟩
    · exact Or.inr ⟨b, h⟩
  · rintro (⟨a, h⟩ | ⟨b, h⟩)
    · exact ⟨Sum.inl a, h⟩
    · exact ⟨Sum.inr b, h⟩

theorem available_of_joint (hk : d * k + h + D.card = n) {u : Word h n}
    (hu : univ.image (joint v u) = Dᶜ) : Available D v := by
  have hi := full_image_injective (slots_card D hk) hu
  constructor
  · intro a b hab
    exact Sum.inl.inj (show (Sum.inl a : Slots d k h) = Sum.inl b from hi hab)
  · rw [← hu, joint_image]
    exact subset_union_left

theorem free_card (hk : d * k + h + D.card = n) (hv : Available D v) :
    (Dᶜ \ univ.image (labels v)).card = h := by
  rw [card_sdiff_of_subset hv.2, card_compl, Fintype.card_fin,
    card_image_of_injective _ hv.1, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.mul_comm k d]
  omega

theorem joint_iff (hk : d * k + h + D.card = n) (hv : Available D v) (u : Word h n) :
    univ.image (joint v u) = Dᶜ ↔ unordered u = Dᶜ \ univ.image (labels v) := by
  rw [joint_image]
  constructor
  · intro he
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      have hh := mem_sdiff.mp hz
      have hz' : z ∈ univ.image (labels v) ∪ unordered u := he.symm ▸ hh.1
      exact (mem_union.mp hz').resolve_left hh.2
    · rw [free_card hk hv]
      exact card_image_le.trans (by simp)
  · intro he
    rw [he, union_sdiff_of_subset hv.2]

end

end SteinerMatchings.Design
