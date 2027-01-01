module

public import ArrayPermanents.Extrema.Fibres

@[expose] public section

/-! Admissible groups and the parity obstruction in each dimension. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open PerfectCovers.Groups

theorem admissible_group (hn : 0 < n) (he : ¬ exceptional d n) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
      Fintype.card G = n ∧ d • (∑ y : G, y) = 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  by_cases hd : Even d
  · exact ⟨ZMod n,inferInstance,inferInstance,ZMod.card n,even_multiple hd _⟩
  have ho : Odd d := Nat.not_even_iff_odd.mp hd
  have hh : n % 4 ≠ 2 := fun h => he ⟨ho,h⟩
  by_cases h : Odd n
  · refine ⟨ZMod n,inferInstance,inferInstance,ZMod.card n,?_⟩
    rw [odd_total (by rwa [ZMod.card]),smul_zero]
  rw [Nat.odd_iff] at h
  have hf : 4 ∣ n := by omega
  obtain ⟨k,hk⟩ := hf
  have hp : 0 < 2*k := by omega
  let _ : NeZero (2*k) := ⟨hp.ne'⟩
  refine ⟨ZMod 2 × ZMod (2*k),inferInstance,inferInstance,?_,?_⟩
  · rw [Fintype.card_prod,ZMod.card,ZMod.card]
    omega
  · rw [paired_total (by rw [ZMod.card]; exact even_two)
        (by rw [ZMod.card]; exact even_two_mul k), smul_zero]

theorem admissible_order {G : Type} [AddCommGroup G] [Fintype G]
    (hc : Fintype.card G = n) (hb : d • (∑ y : G, y) = 0) : ¬ exceptional d n := by
  rintro ⟨⟨k,hk⟩,hn⟩
  rw [hk,add_smul,one_smul,Nat.mul_comm,mul_smul,total_twice G,smul_zero,zero_add] at hb
  exact PerfectCovers.Binary.nonzero_total (G:=G) (by rwa [hc]) hb

theorem additive_of_balance {G : Type} [AddCommGroup G] [Fintype G]
    {a : Labels d n G} (ha : Regular a 1) (hb : balance a = 0) :
    IsAdditive (model a 1) := by
  rw [balance_of_regular ha, one_smul] at hb
  refine ⟨G,inferInstance,inferInstance,fun i => Equiv.ofBijective (a i) (ha.bijective i),hb,?_⟩
  intro x
  simp [model,defect]

end

end ArrayPermanents.Extrema
