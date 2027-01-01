module

public import NearTransversals.Exceptional

@[expose] public section

/-! Each missing reward on a principal row is matched to a distinct later twin. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]

def mate (A : I → Finset L) (i : I) := if h : Twin A i then h.partner.choose else i

def early (A : I → Finset L) (σ : Ranking I) :=
  univ.filter (fun i => Principal A i ∧ ¬rewarded A σ i)

variable {A : I → Finset L} {i j : I} {σ : Ranking I}

theorem Twin.mate_spec (h : Twin A i) :
    mate A i ≠ i ∧ touch A i = {i,mate A i} := by
  rw [mate,dif_pos h]
  exact h.partner.choose_spec

theorem Twin.mate_mem (h : Twin A i) : mate A i ∈ touch A i := by
  rw [h.mate_spec.2]
  simp

theorem Twin.mate_eq (h : Twin A i) (ha : Short A) : A (mate A i) = A i :=
  h.same ha h.mate_mem

theorem Twin.mate_mate (h : Twin A i) (ha : Short A) : mate A (mate A i) = i := by
  have hh := h.other ha h.mate_mem
  have hu := hh.mate_mem
  rw [touch_congr (h.mate_eq ha),h.mate_spec.2,mem_insert,mem_singleton] at hu
  exact hu.resolve_right hh.mate_spec.1

theorem early_twin (he : i ∈ early A σ) : Twin A i := by
  obtain ⟨hp,hr⟩ := (mem_filter.mp he).2
  exact hp.resolve_right fun h => hr (Or.inl h.1)

theorem early_reward (ha : Short A) (he : i ∈ early A σ) : mate A i ∈ rewards A σ := by
  have ht := early_twin he
  have hh := ht.mate_eq ha
  have hn := (mem_filter.mp he).2.2
  have hl : σ i < σ (mate A i) := by
    refine lt_of_not_ge fun h => ?_
    have hne : σ (mate A i) ≠ σ i := fun e => ht.mate_spec.1 (σ.injective e)
    exact hn (Or.inr ⟨ht.1,mate A i,mem_before.mpr (lt_of_le_of_ne h hne),hh⟩)
  exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨by rw [hh,ht.1],i,mem_before.mpr hl,hh.symm⟩⟩

theorem early_le (ha : Short A) (σ : Ranking I) : (early A σ).card ≤ (rewards A σ).card := by
  apply card_le_card_of_injOn (mate A) (fun _ h => early_reward ha h)
  intro i hi j hj he
  exact (early_twin hi).mate_mate ha |>.symm.trans
    ((congrArg (mate A) he).trans ((early_twin hj).mate_mate ha))

theorem rewards_bound (ha : Short A) (σ : Ranking I) :
    Fintype.card I ≤ (badRows A).card + 2*(rewards A σ).card := by
  have hs : (univ : Finset I) ⊆ badRows A ∪ (early A σ ∪ rewards A σ) := by
    intro i _
    simp only [badRows,early,rewards,mem_union,mem_filter,mem_univ,true_and]
    by_cases hp : Principal A i <;> by_cases hr : rewarded A σ i <;> simp [hp,hr]
  have he := (card_le_card hs).trans (card_union_le _ _)
  rw [card_univ] at he
  have hh := card_union_le (early A σ) (rewards A σ)
  have := early_le ha σ
  omega

end

end NearTransversals.Reveal
