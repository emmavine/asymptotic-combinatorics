module

public import Gray.FoldContacts

/-!
# Pairing the ends of a forest of paths
-/

@[expose] public section

namespace GrayFold.Ports

open SimpleGraph

variable {V : Type*}

noncomputable abbrev deg (G : SimpleGraph V) (x : V) := (G.neighborSet x).ncard

lemma otherEndConnected [Finite V] (G : SimpleGraph V) (hc : G.Connected)
    (hd : ∀ x, deg G x = 1 ∨ deg G x = 2) (x : V) (hx : deg G x = 1) :
    ∃! y, y ≠ x ∧ deg G y = 1 := by
  classical
  let := Fintype.ofFinite V
  let F := Finset.univ.filter fun y => deg G y = 1
  have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  have he : 2 * G.edgeFinset.card + F.card = 2 * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    change _ + (Finset.univ.filter (fun y => deg G y = 1)).card = _
    rw [Finset.card_filter,← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : V, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← G.ncard_neighborSet y]
        change deg G y + (if deg G y = 1 then 1 else 0) = 2
        rcases hd y with h|h <;> rw [h] <;> decide
      _ = _ := by simp [mul_comm]
  have hmin := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← G.edgeFinset_card] at hmin
  have hpos := Finset.card_pos.mpr (show F.Nonempty from ⟨x,hxF⟩)
  have hc' : (F.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxF]; omega
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hc'
  have hy' : ∀ z, z ≠ x ∧ deg G z = 1 ↔ z = y := by
    intro z
    rw [← show z ∈ ({y} : Finset V) ↔ z = y from Finset.mem_singleton,← hy]
    simp [F]
  exact ⟨y,(hy' _).mpr rfl,fun z hz => (hy' z).mp hz⟩

lemma componentDegree [Finite V] {G : SimpleGraph V} (C : G.ConnectedComponent) (x : C) :
    deg C.toSimpleGraph x = deg G x.val := by
  have he : (Subtype.val '' C.toSimpleGraph.neighborSet x) = G.neighborSet x.val := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y,C.mem_supp_of_adj_mem_supp x.property hy⟩,hy,rfl⟩
  unfold deg
  rw [← he,Set.ncard_image_of_injective _ Subtype.val_injective]

lemma otherEnd [Finite V] (G : SimpleGraph V) (hd : ∀ x, deg G x ≤ 2)
    (x : V) (hx : deg G x = 1) :
    ∃! y, y ≠ x ∧ deg G y = 1 ∧ G.Reachable x y := by
  let C := G.connectedComponentMk x
  have hd' : ∀ z : C, deg C.toSimpleGraph z = 1 ∨ deg C.toSimpleGraph z = 2 := by
    intro z
    rw [componentDegree]
    have hz : (G.neighborSet z.val).Nonempty := by
      have hh := C.reachable_of_mem_supp z.property (show x ∈ C.supp from rfl)
      obtain ⟨p⟩ := hh
      by_cases he : z.val = x
      · rw [he]
        exact Set.nonempty_of_ncard_ne_zero (by change deg G x ≠ 0; omega)
      · exact ⟨p.snd,p.adj_snd (fun h => he h.eq)⟩
    have hp : 0 < deg G z.val := (Set.ncard_pos (Set.toFinite _)).mpr hz
    have := hd z.val
    omega
  let x' : C := ⟨x,rfl⟩
  have hx' : deg C.toSimpleGraph x' = 1 := (componentDegree C x').trans hx
  obtain ⟨y,⟨hy,hdy⟩,hu⟩ := otherEndConnected _ C.connected_toSimpleGraph hd' x' hx'
  refine ⟨y.val,⟨fun h => hy (Subtype.ext h), (componentDegree C y).symm.trans hdy,
    C.reachable_of_mem_supp x'.property y.property⟩,?_⟩
  rintro z ⟨hne,hdeg,hr⟩
  have hz : z ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.eq.mpr hr.symm
  exact congrArg Subtype.val (hu ⟨z,hz⟩ ⟨fun h => hne (congrArg Subtype.val h),
    (componentDegree C _).trans hdeg⟩)

theorem pairEnds [Finite V] {P : Type*} (G : SimpleGraph V) (hd : ∀ x, deg G x ≤ 2)
    (pos : P ↪ V) (hp : ∀ x, deg G x = 1 ↔ x ∈ Set.range pos) :
    ∃ f : P → P, Function.Involutive f ∧ (∀ p, f p ≠ p) ∧
      ∀ p q, G.Reachable (pos p) (pos q) ↔ q = p ∨ q = f p := by
  have he : ∀ p, deg G (pos p) = 1 := fun p => (hp _).mpr ⟨p,rfl⟩
  have aux : ∀ p, ∃! q, q ≠ p ∧ G.Reachable (pos p) (pos q) := by
    intro p
    obtain ⟨y,⟨hne,hy,hr⟩,hu⟩ := otherEnd G hd _ (he p)
    obtain ⟨q,rfl⟩ := (hp _).mp hy
    refine ⟨q,⟨fun h => hne (congrArg pos h),hr⟩,?_⟩
    exact fun r h => pos.injective (hu _ ⟨pos.injective.ne h.1,he r,h.2⟩)
  choose f hf using fun p => (aux p).exists
  refine ⟨f,fun p => (aux (f p)).unique (hf _) ⟨(hf p).1.symm,(hf p).2.symm⟩,
    fun p => (hf p).1,fun p q => ⟨fun h => ?_,?_⟩⟩
  · by_cases heq : q = p
    · exact Or.inl heq
    · exact Or.inr ((aux p).unique ⟨heq,h⟩ (hf p))
  · rintro (rfl|rfl)
    · exact Reachable.refl _
    · exact (hf _).2

end GrayFold.Ports
