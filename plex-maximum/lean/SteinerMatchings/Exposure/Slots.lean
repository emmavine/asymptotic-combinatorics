module

public import SteinerMatchings.Reading
public import NearTransversals.LogScore

@[expose] public section

/-! Occurrences shared by several rows or repeated within a row. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {d n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def slots (S : I → Finset (Fin d)) : Finset (I × Fin d) :=
  univ.filter (fun p => p.2 ∈ S p.1)

def readSlot (v : I → Word d n) (p : I × Fin d) := v p.1 p.2

def supports (S : I → Finset (Fin d)) (v : I → Word d n) (i : I) := (S i).image (v i)

theorem slots_card (S : I → Finset (Fin d)) : (slots S).card = ∑ i, (S i).card := by
  rw [slots,card_filter,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => by simp

theorem slots_lower {S : I → Finset (Fin d)} (h : ∀ i, (S i).Nonempty) :
    Fintype.card I ≤ (slots S).card := by
  rw [slots_card]
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using sum_le_sum (s := univ)
    (fun i _ => show 1 ≤ (S i).card from card_pos.mpr (h i))

theorem slots_upper (S : I → Finset (Fin d)) : (slots S).card ≤ d * Fintype.card I := by
  rw [slots_card]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => card_le_univ (S i))

theorem hist_slots (S : I → Finset (Fin d)) (v : I → Word d n) (x : Fin n) :
    Words.hist (slots S) (readSlot v) x = ∑ i, Words.hist (S i) (v i) x := by
  rw [Words.hist,slots,filter_filter,card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Words.hist,card_filter,← sum_filter,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  rw [mem_filter,mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _,h⟩⟩

/-- Letters occurring exactly once, assigned to their row. -/
def unique (S : I → Finset (Fin d)) (v : I → Word d n) (i : I) :=
  lone (supports S v) i ∩ Words.singles (Words.hist (S i) (v i))

variable (S : I → Finset (Fin d)) (v : I → Word d n)

theorem unique_disjoint : Set.PairwiseDisjoint (univ : Finset I) (unique S v) := by
  intro i _ j _ hne
  refine disjoint_left.mpr fun x hi hj => hne ?_
  have hi' := lone_owner (mem_inter.mp hi).1
  have hj' := lone_owner (mem_inter.mp hj).1
  exact singleton_inj.mp (hi'.symm.trans hj')

theorem unique_union :
    Words.singles (Words.hist (slots S) (readSlot v)) = univ.biUnion (unique S v) := by
  ext x
  rw [Words.mem_singles,hist_slots,mem_biUnion]
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show
        (∑ i, Words.hist (S i) (v i) x) ≠ 0 by omega)
    have hx : x ∈ supports S v i := Words.hist_pos.mp (Nat.pos_of_ne_zero hi)
    have hc : owners (supports S v) x = {i} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_owners.mpr hx))
      intro j hj
      rw [mem_singleton]
      by_contra hn
      have hh := sum_le_sum_of_subset (f := fun t => Words.hist (S t) (v t) x)
        (subset_univ ({j,i} : Finset I))
      rw [sum_pair hn] at hh
      have hp := Words.hist_pos.mpr (show x ∈ supports S v j from mem_owners.mp hj)
      omega
    refine ⟨i,mem_univ _,mem_inter.mpr ⟨mem_lone.mpr ⟨hx,by rw [hc,card_singleton]⟩,
      Words.mem_singles.mpr ?_⟩⟩
    have hu := single_le_sum (f := fun t => Words.hist (S t) (v t) x)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · rintro ⟨i,_,hi⟩
    obtain ⟨hl,hh⟩ := mem_inter.mp hi
    rw [sum_eq_single i,Words.mem_singles.mp hh]
    · intro j _ hj
      apply Nat.eq_zero_of_not_pos
      intro hp
      have he := mem_owners.mpr (show x ∈ supports S v j from Words.hist_pos.mp hp)
      rw [lone_owner hl,mem_singleton] at he
      exact hj he
    · simp

theorem unique_product (f : Fin n → ℝ) :
    ∏ x ∈ Words.singles (Words.hist (slots S) (readSlot v)), f x =
      ∏ i, ∏ x ∈ unique S v i, f x := by
  rw [unique_union,prod_biUnion (unique_disjoint S v)]

end Exposure

end

end SteinerMatchings
