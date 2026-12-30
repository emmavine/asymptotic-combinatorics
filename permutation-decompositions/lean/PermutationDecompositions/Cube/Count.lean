module

public import PermutationDecompositions.Cube.Images

@[expose] public section

/-! Exact one-point counts and upper bounds on two-point counts. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Cube

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {b : ℕ}

variable {M} {I J : Finset V}

def side (I J : Finset V) (P : Finset (Fin b)) := if Even P.card then I else J

theorem color (h : Sides G I J) (f : Tuple M b) (P : Finset (Fin b)) (x : V) :
    shift M f P x ∈ side I J P ↔ x ∈ I := by
  induction P using Finset.induction_on with
  | empty => simp [shift_empty,side]
  | @insert j P hj ih =>
    rw [shift_insert f hj]
    have hx := M.adjacent (f.1 j) (shift M f P x)
    rcases h.shape with ⟨rfl,rfl⟩ | ⟨_,hb⟩
    · simp [side]
    rw [← ih,side,side,card_insert_of_notMem hj]
    simp only [Nat.even_add_one]
    by_cases hp : Even P.card
    · rw [if_neg (not_not.mpr hp),if_pos hp]
      exact (hb _ _ hx).symm
    rw [if_pos hp,if_neg hp]
    exact hb _ _ hx.symm

abbrev Draw (M : Moves G A ι) (I : Finset V) (b : ℕ) := Tuple M b × ↥I

def atSet (P : Finset (Fin b)) (z : Draw M I b) : V := shift M z.1 P z.2.1

theorem one_count (h : Sides G I J) (P : Finset (Fin b)) {x : V} (hx : x ∈ side I J P) :
    (univ.filter fun z : Draw M I b => atSet P z = x).card = (pool M b).card := by
  refine card_bij (fun z _ => z.1.1) (fun z _ => z.1.2) ?_ ?_
  · rintro ⟨f,z⟩ hz ⟨g,w⟩ hw he
    have e : f = g := Subtype.ext he
    subst g
    have ha := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    have hzw : z = w := Subtype.ext ((shift M f P).injective ha)
    rw [hzw]
  · intro f hf
    let u : Tuple M b := ⟨f,hf⟩
    let z := (shift M u P).symm x
    have hz : shift M u P z = x := Equiv.apply_symm_apply _ _
    have hi := (color h u P z).mp (by rwa [hz])
    exact ⟨(u,⟨z,hi⟩),mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩

theorem pair_count (P Q : Finset (Fin b)) (x y : V) :
    (univ.filter fun z : Draw M I b => atSet P z = x ∧ atSet Q z = y).card ≤
        (hits M P Q x y).card := by
  refine card_le_card_of_injOn (fun z => z.1.1) ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨z.1.2,z.1.2,z.2.1,(mem_filter.mp hz).2⟩
  · rintro ⟨f,z⟩ hz ⟨g,w⟩ hw he
    have e : f = g := Subtype.ext he
    subst g
    have ha := (mem_filter.mp hz).2.1.trans (mem_filter.mp hw).2.1.symm
    have hzw : z = w := Subtype.ext ((shift M f P).injective ha)
    rw [hzw]

end Cube

end

end PermutationDecompositions
