module

public import PositivePermanents.Applications.Count
public import ArrayPermanents.Extrema.Defects

@[expose] public section

/-! The sum in a cyclic group of even order. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema Applications

namespace Cyclic

variable {d n m q : ℕ}

theorem total [NeZero q] : (∑ x : ZMod q, x) = ((∑ i ∈ range q, i : ℕ) : ZMod q) := by
  rw [Nat.cast_sum]
  refine sum_bij' (fun x _ => x.val) (fun i _ => (i : ZMod q)) ?_
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)
  · exact fun x _ => (ZMod.natCast_zmod_val x).symm

theorem nonzero [NeZero q] (he : Even q) : (∑ x : ZMod q, x) ≠ 0 := by
  obtain ⟨k,hk⟩ := he
  have hp := NeZero.pos q
  have hk' : q = k*2 := by omega
  have hs : (∑ i ∈ range q, i) = k*(q-1) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [sum_range_id_mul_two,hk']
    ring
  rw [total,hs,Ne, ZMod.natCast_eq_zero_iff]
  rintro ⟨l,hl⟩
  rw [hk',mul_assoc] at hl
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hl
  omega

theorem odd_smul {G : Type} [AddCommGroup G] [Fintype G] (hm : Odd m) :
    m • (∑ x : G, x) = ∑ x : G, x := by
  obtain ⟨k,hk⟩ := hm
  rw [hk,add_smul,one_smul,Nat.mul_comm,mul_smul,PerfectCovers.Groups.total_twice G,
    smul_zero,zero_add]

theorem labels (d : ℕ) [NeZero q] (hn : n = q*m) :
    ∃ a : Labels d n (ZMod q), Regular a m := by
  have hc : Fintype.card (ZMod q × Fin m) = n := by
    rw [Fintype.card_prod,ZMod.card,Fintype.card_fin,hn]
  let b := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun _ x => (b x).1,fun i y => ?_⟩
  have ht : univ.filter (fun t => (b t).1 = y) =
      univ.image (fun z : Fin m => b.symm (y,z)) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      exact ⟨(b t).2,by rw [← h,Prod.mk.eta,b.symm_apply_apply]⟩
    · rintro ⟨z,rfl⟩
      simp
  suffices hh : (univ.filter (fun t => (b t).1 = y)).card = m by
    unfold fibre
    simpa only using hh
  rw [ht,card_image_of_injective _ (by
    intro z z' h
    exact (Prod.mk.inj (b.symm.injective h)).2),card_univ,Fintype.card_fin]

end Cyclic

end

end PositivePermanents
