module

public import LatinPlexes.Weights
public import LatinPlexes.Fibres.Diagonal
public import LatinPlexes.Upper.Cells

@[expose] public section

/-! Slot assignments for each part and letter, including empty incidence sets. -/

namespace LatinPlexes.Lifts

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Entry Diagonal)
open LatinPlexes.Fibres LatinPlexes.Tensor

variable {n r k : ℕ} {L : Square n} {S : Finset (Cell n)} {D : Finset (Entry (r*n))}

abbrev Incidence (L : Square n) (S : Finset (Cell n)) (i : Fin 3) (x : Fin n) :=
  ↥(S.filter fun c => label L i c = x)

abbrev Assignment (L : Square n) (r : ℕ) (S : Finset (Cell n)) :=
  ∀ (i : Fin 3) (x : Fin n), Incidence L S i x ↪ Fin r

variable {i : Fin 3} {x : Fin n}

def forget (z : Incidence L S i x) : ↥S := ⟨z.val,(mem_filter.mp z.property).1⟩

theorem label_forget (z : Incidence L S i x) : label L i (forget z) = x :=
  (mem_filter.mp z.property).2

theorem incidence_card (L : Square n) (S : Finset (Cell n)) (i : Fin 3) (x : Fin n) :
    Fintype.card (Incidence L S i x) = degree L S i x := Fintype.card_coe _

theorem bounded (f : Assignment L r S) : Bounded L r S := by
  intro i x
  simpa only [incidence_card,Fintype.card_fin] using Fintype.card_le_of_embedding (f i x)

theorem assignment_card (L : Square n) (r : ℕ) (S : Finset (Cell n)) :
    Fintype.card (Assignment L r S) =
      ∏ i : Fin 3, ∏ x : Fin n, r.descFactorial (degree L S i x) := by
  unfold Assignment
  simp only [Fintype.card_pi,Fintype.card_embedding_eq,Fintype.card_fin,incidence_card]

theorem weighted_card (hs : Bounded L r S) :
    Fintype.card (Assignment L r S) * cost L r S = r.factorial^(3*n) := by
  rw [assignment_card,cost,← prod_mul_distrib]
  calc
    _ = ∏ _i : Fin 3, ∏ _x : Fin n, r.factorial := by
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun x _ => by
        rw [deficit,mul_comm,Nat.factorial_mul_descFactorial (hs i x)]
    _ = _ := by simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm n 3]

def coordinate (f : Assignment L r S) (c : ↥S) (i : Fin 3) : Fin (r*n) :=
  copies n r (f i (label L i c) ⟨c,mem_filter.mpr ⟨c.property,rfl⟩⟩,label L i c)

theorem coordinate_base (f : Assignment L r S) (c : ↥S) (i : Fin 3) :
    base (coordinate f c i) = label L i c := base_copies _

theorem coordinate_slot (f : Assignment L r S) (c : ↥S) (hx : label L i c = x) :
    slot (coordinate f c i) = f i x ⟨c,mem_filter.mpr ⟨c.property,hx⟩⟩ := by
  subst x
  exact slot_copies _

theorem slot_forget (f : Assignment L r S) (z : Incidence L S i x) :
    slot (coordinate f (forget z) i) = f i x z :=
  coordinate_slot f (forget z) (label_forget z)

theorem coordinate_injective (f : Assignment L r S) (i : Fin 3) :
    Function.Injective fun c => coordinate f c i := by
  intro c d h
  change coordinate f c i = coordinate f d i at h
  have hb : label L i c = label L i d := by
    rw [← coordinate_base f c i,← coordinate_base f d i,h]
  have hs := congrArg (slot (n := n) (r := r)) h
  rw [coordinate_slot f c hb,coordinate_slot f d (i := i) rfl] at hs
  exact congrArg forget ((f i _).injective hs)

end

end LatinPlexes.Lifts
