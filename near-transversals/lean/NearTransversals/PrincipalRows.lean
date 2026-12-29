module

public import NearTransversals.PrincipalError
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! Characterization of principal words by frequencies and disjointness. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]

def group (A : I → Finset L) (S : Finset L) := univ.filter (fun i => A i = S)

def freq (A : I → Finset L) (S : Finset L) := (group A S).card

def needed (S : Finset L) := if S.card = 1 then 1 else 2

def ValidSize (S : Finset L) := S.card = 1 ∨ S.card = 3

def Avoid (S : Finset L) (A : I → Finset L) := ∀ j, Disjoint S (A j)

def Good (A : I → Finset L) := ∀ S, 0 < freq A S →
  ValidSize S ∧ freq A S = needed S ∧ ∀ T, 0 < freq A T → T ≠ S → Disjoint S T

variable {A : I → Finset L} {S T : Finset L} {i j : I}

theorem ValidSize.pos (h : ValidSize S) : S.Nonempty := by
  rw [← card_pos]
  unfold ValidSize at h
  omega

@[simp] theorem mem_group : i ∈ group A S ↔ A i = S := by simp [group]

theorem freq_pos : 0 < freq A S ↔ ∃ i, A i = S := by
  simp [freq, card_pos, Finset.Nonempty]

theorem freq_self (A : I → Finset L) (i : I) : 0 < freq A (A i) := freq_pos.mpr ⟨i,rfl⟩

theorem avoid_iff : Avoid S A ↔ ∀ T, 0 < freq A T → Disjoint S T := by
  constructor
  · intro h T ht
    obtain ⟨i,rfl⟩ := freq_pos.mp ht
    exact h i
  · exact fun h i => h _ (freq_self A i)

theorem PureRows.size (hp : PureRows A) (i : I) : ValidSize (A i) :=
  (hp i).elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)

theorem PureRows.short (hp : PureRows A) : Short A := by
  intro i
  rcases hp.size i with h | h <;> omega

theorem PureRows.equal (hp : PureRows A) (h : j ∈ touch A i) : A j = A i := by
  rcases hp i with ht | h1
  · exact ht.same hp.short h
  obtain ⟨x,hx,hj⟩ := mem_touch.mp h
  have he : lone A i = A i := eq_of_subset_of_card_le (lone_subset _ _) (by rw [h1.1,h1.2])
  have ho := lone_owner (show x ∈ lone A i by rwa [he])
  have hu : j ∈ Reveal.owners A x := mem_owners.mpr hj
  rw [ho,mem_singleton] at hu
  rw [hu]

theorem PureRows.owners (hp : PureRows A) {x : L} (hx : x ∈ A i) :
    group A (A i) = Reveal.owners A x := by
  ext j
  rw [mem_group,mem_owners]
  exact ⟨fun e => e.symm ▸ hx, fun h => hp.equal (mem_touch.mpr ⟨x,hx,h⟩)⟩

theorem PureRows.freq_eq (hp : PureRows A) (i : I) : freq A (A i) = needed (A i) := by
  obtain ⟨x,hx⟩ := (hp.size i).pos
  rw [freq,hp.owners hx,needed]
  rcases hp i with ht | h1
  · rw [ht.owner hx,ht.two,ht.1]; decide
  · have he : lone A i = A i := eq_of_subset_of_card_le (lone_subset _ _) (by rw [h1.1,h1.2])
    rw [lone_owner (show x ∈ lone A i by rwa [he]),h1.1,if_pos rfl,card_singleton]

theorem PureRows.good (hp : PureRows A) : Good A := by
  intro S hs
  obtain ⟨i,rfl⟩ := freq_pos.mp hs
  refine ⟨hp.size i,hp.freq_eq i,?_⟩
  intro T ht hn
  obtain ⟨j,rfl⟩ := freq_pos.mp ht
  exact disjoint_left.mpr fun x hx hj => hn (hp.equal (mem_touch.mpr ⟨x,hx,hj⟩))

theorem Good.pure (h : Good A) : PureRows A := by
  intro i
  obtain ⟨hs,hf,hd⟩ := h _ (freq_self A i)
  have he : touch A i = group A (A i) := by
    ext j
    rw [mem_touch,mem_group]
    constructor
    · rintro ⟨x,hx,hj⟩
      exact Classical.byContradiction fun hn => disjoint_left.mp (hd _ (freq_self A j) hn) hx hj
    · intro hj
      obtain ⟨x,hx⟩ := hs.pos
      exact ⟨x,hx,hj.symm ▸ hx⟩
  have ho (x : L) (hx : x ∈ A i) : (owners A x).card = needed (A i) := by
    have hu : owners A x = group A (A i) := by
      apply Subset.antisymm
      · rw [← he]; exact owners_subset_touch hx
      · intro j hj
        exact mem_owners.mpr ((mem_group.mp hj).symm ▸ hx)
    rw [hu]; exact hf
  rcases hs with h1 | h3
  · right
    have hl : lone A i = A i := by
      refine Subset.antisymm (lone_subset _ _) fun x hx => mem_lone.mpr ⟨hx,?_⟩
      rw [ho x hx,needed,h1,if_pos rfl]
    exact ⟨h1,by rw [hl,h1]⟩
  · left
    refine ⟨h3,card_eq_zero.mpr ?_,?_⟩
    · apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,hc⟩ := mem_lone.mp hx
      rw [ho x hx,needed,h3] at hc
      contradiction
    · rw [he]
      change freq A (A i) ≤ 2
      rw [hf,needed,h3]
      decide

end

end NearTransversals.Reveal
