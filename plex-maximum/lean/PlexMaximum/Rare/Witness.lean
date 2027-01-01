module

public import PlexMaximum.Rare.Profile

@[expose] public section

/-! Two explicit disjoint transversals, using the two nonzero shifts. -/

namespace PlexMaximum.Rare

open NearTransversals Finset
open scoped Classical
open LatinPlexes (degree label full)

noncomputable section

variable {q : ℕ} [NeZero q] (a : Fin (3*q) ≃ Letter q)

def edge (c : ZMod 3) (i : Fin (3*q)) : Cell (3*q) :=
  (i, a.symm ((a i).1, (a i).2+c))

theorem symbol_edge {c : ZMod 3} (hc : c ≠ 0) (i : Fin (3*q)) :
    a (label (twist a) 2 (edge a c i)) = (2 * (a i).1,2 * (a i).2+c) := by
  change a (twist a i (a.symm ((a i).1,(a i).2+c))) = _
  rw [twist_label,a.apply_symm_apply]
  have he : ¬((a i).2 = 0 ∧ (a i).2+c = 0) := by
    rintro ⟨hu,hv⟩
    rw [hu,zero_add] at hv
    exact hc hv
  simp only [if_neg he,add_zero,two_mul,add_assoc]

theorem edge_perm (ho : Odd q) {c : ZMod 3} (hc : c ≠ 0) (k : Fin 3) :
    Function.Bijective fun i => label (twist a) k (edge a c i) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  fin_cases k
  · exact h
  · change a.symm ((a i).1, (a i).2+c) = a.symm ((a j).1, (a j).2+c) at h
    have hz := a.symm.injective h
    rw [Prod.mk.injEq] at hz
    exact a.injective (Prod.ext hz.1 (add_right_cancel hz.2))
  · change label (twist a) 2 (edge a c i) = label (twist a) 2 (edge a c j) at h
    have hz := congrArg a h
    rw [symbol_edge a hc,symbol_edge a hc,Prod.mk.injEq] at hz
    have hu : IsUnit (2:ZMod q) := by
      simpa using (ZMod.isUnit_iff_coprime 2 q).mpr ho.coprime_two_right.symm
    exact a.injective (Prod.ext (hu.mul_right_inj.mp hz.1)
      (mul_left_cancel₀ (by decide : (2:ZMod 3) ≠ 0) (add_right_cancel hz.2)))

theorem one_each (ho : Odd q) {c : ZMod 3} (hc : c ≠ 0) (k : Fin 3) (x : Fin (3*q)) :
    degree (twist a) (univ.image (edge a c)) k x = 1 := by
  obtain ⟨i,hi⟩ := (edge_perm a ho hc k).2 x
  apply card_eq_one.mpr
  use edge a c i
  ext e
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact congrArg _ ((edge_perm a ho hc k).1 (h'.trans hi.symm))
  · rintro rfl
    exact ⟨mem_image_of_mem _ (mem_univ _),hi⟩

theorem duplex_pos (ho : Odd q) : 0 < full (twist a) 2 := by
  let S := univ.image (edge a 1)
  let T := univ.image (edge a 2)
  have hd : Disjoint S T := by
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,h⟩ := mem_image.mp he'
    have hj : j = i := congrArg Prod.fst h
    subst j
    have hx : ((a i).1, (a i).2+2) = ((a i).1, (a i).2+1) :=
      a.symm.injective (congrArg Prod.snd h)
    exact (by decide : (2:ZMod 3) ≠ 1) (add_left_cancel (congrArg Prod.snd hx))
  refine card_pos.mpr ⟨S ∪ T,LatinPlexes.Upper.tight.mpr (fun k x => ?_)⟩
  rw [degree,filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
  exact congrArg₂ (·+·) (one_each a ho one_ne_zero k x)
    (one_each a ho (by decide : (2:ZMod 3) ≠ 0) k x)

end

end PlexMaximum.Rare
