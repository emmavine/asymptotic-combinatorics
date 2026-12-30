module

public import NearTransversals.FirstRank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union

@[expose] public section

/-! Letter incidence and exposure in a random order of the rows. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]

def owners (A : I → Finset L) (x : L) : Finset I := univ.filter (fun i => x ∈ A i)

def touch (A : I → Finset L) (i : I) := (A i).biUnion (owners A)

def lone (A : I → Finset L) (i : I) := (A i).filter fun x => (owners A x).card = 1

def common (A : I → Finset L) (i : I) := A i \ lone A i

def before (σ : Ranking I) (i : I) : Finset I := univ.filter (fun j => σ j < σ i)

def seen (A : I → Finset L) (σ : Ranking I) (i : I) := (before σ i).biUnion A

def old (A : I → Finset L) (σ : Ranking I) (i : I) := A i ∩ seen A σ i

def Heavy (A : I → Finset L) (i : I) := ∃ x ∈ A i, 3 ≤ (owners A x).card

variable {A : I → Finset L} {i j : I} {x : L} {σ : Ranking I}

@[simp] theorem mem_owners : i ∈ owners A x ↔ x ∈ A i := by simp [owners]

@[simp] theorem mem_touch : j ∈ touch A i ↔ ∃ x ∈ A i, x ∈ A j := by simp [touch]

@[simp] theorem mem_lone : x ∈ lone A i ↔ x ∈ A i ∧ (owners A x).card = 1 := by simp [lone]

theorem mem_common : x ∈ common A i ↔ x ∈ A i ∧ 2 ≤ (owners A x).card := by
  rw [common, mem_sdiff, mem_lone]
  constructor
  · rintro ⟨hx,hh⟩
    have hu := card_pos.mpr (show (owners A x).Nonempty from ⟨i,mem_owners.mpr hx⟩)
    have hn : (owners A x).card ≠ 1 := fun e => hh ⟨hx,e⟩
    exact ⟨hx,by omega⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun he => (Nat.ne_of_gt h) he.2⟩

@[simp] theorem mem_before : j ∈ before σ i ↔ σ j < σ i := by simp [before]

theorem mem_seen : x ∈ seen A σ i ↔ ¬First σ i (owners A x) := by
  simp [seen, First, and_comm]

theorem self_touch (h : (A i).Nonempty) : i ∈ touch A i := by
  obtain ⟨x,hx⟩ := h
  exact mem_touch.mpr ⟨x,hx,hx⟩

theorem lone_subset (A : I → Finset L) (i : I) : lone A i ⊆ A i := filter_subset _ _

theorem common_subset (A : I → Finset L) (i : I) : common A i ⊆ A i := sdiff_subset

theorem common_card (A : I → Finset L) (i : I) :
    (common A i).card + (lone A i).card = (A i).card :=
  card_sdiff_add_card_eq_card (lone_subset _ _)

theorem lone_owner (hx : x ∈ lone A i) : owners A x = {i} := by
  obtain ⟨hx,hc⟩ := mem_lone.mp hx
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_owners.mpr hx))
    (by simpa using hc.le)).symm

theorem old_common (A : I → Finset L) (σ : Ranking I) (i : I) :
    old A σ i ⊆ common A i := by
  intro x hx
  obtain ⟨hx,ho⟩ := mem_inter.mp hx
  refine mem_sdiff.mpr ⟨hx,fun hl => ?_⟩
  rw [mem_seen, lone_owner hl] at ho
  exact ho (by simp [First])

theorem old_disjoint (A : I → Finset L) (σ : Ranking I) (i : I) :
    Disjoint (old A σ i) (lone A i) :=
  disjoint_left.mpr fun _ hx => (mem_sdiff.mp (old_common _ _ _ hx)).2

theorem old_lone_le (A : I → Finset L) (σ : Ranking I) (i : I) :
    (old A σ i).card + (lone A i).card ≤ (A i).card := by
  rw [← common_card A i]
  exact Nat.add_le_add_right (card_le_card (old_common _ _ _)) _

theorem old_zero : (old A σ i).card = 0 ↔ First σ i (touch A i) := by
  rw [card_eq_zero, old, ← not_nonempty_iff_eq_empty]
  constructor
  · intro h j hj
    obtain ⟨x,hx,hx'⟩ := mem_touch.mp hj
    exact le_of_not_gt fun he => h ⟨x,mem_inter.mpr ⟨hx,
      mem_biUnion.mpr ⟨j,mem_before.mpr he,hx'⟩⟩⟩
  · rintro h ⟨x,hx⟩
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx'
    exact (mem_before.mp hj).not_ge (h j (mem_touch.mpr ⟨x,hx,hxj⟩))

theorem touch_bound (h : ¬Heavy A i) : (touch A i).card ≤ 1 + (A i).card := by
  have he : touch A i ⊆ insert i ((A i).biUnion (fun x => (owners A x).erase i)) := by
    intro j hj
    obtain ⟨x,hx,hx'⟩ := mem_touch.mp hj
    by_cases hji : j = i
    · exact mem_insert.mpr (.inl hji)
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨x,hx,
      mem_erase.mpr ⟨hji,mem_owners.mpr hx'⟩⟩))
  refine (card_le_card he).trans ((card_insert_le _ _).trans ?_)
  rw [add_comm 1]
  apply Nat.add_le_add_right
  refine card_biUnion_le.trans ?_
  have hu (x : L) (hx : x ∈ A i) : ((owners A x).erase i).card ≤ 1 := by
    have hh : ¬3 ≤ (owners A x).card := fun he => h ⟨x,hx,he⟩
    rw [card_erase_of_mem (mem_owners.mpr hx)]
    omega
  simpa using sum_le_sum hu

theorem late_of_full (h : ¬Heavy A i) (he : (old A σ i).card = (A i).card) :
    Last σ i (touch A i) := by
  have hh : old A σ i = A i := eq_of_subset_of_card_le inter_subset_left he.ge
  intro j hj
  obtain ⟨x,hx,hx'⟩ := mem_touch.mp hj
  have hu : x ∈ old A σ i := hh.symm ▸ hx
  obtain ⟨k,hk,hxk⟩ := mem_biUnion.mp (mem_inter.mp hu).2
  have hk' := mem_before.mp hk
  by_contra! hji
  have hsub : ({i,j,k} : Finset I) ⊆ owners A x := by
    simp [insert_subset_iff, hx, hx', hxk]
  have hne : i ≠ j := fun e => hji.ne (congrArg σ e)
  have hne' : i ≠ k := fun e => hk'.ne' (congrArg σ e)
  have hjk : j ≠ k := fun e => (hk'.trans hji).ne' (congrArg σ e)
  exact h ⟨x,hx,by simpa [hne,hne',hjk] using card_le_card hsub⟩

end

end NearTransversals.Reveal
