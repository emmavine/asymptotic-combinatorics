module

public import LatinPlexes.Deficits.Cost
public import LatinPlexes.Fibres.Diagonal
public import LatinPlexes.Holes

@[expose] public section

/-! Each exceptional simple lift omits two copies of the same letter. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Tensor Fibres

namespace Deficits

variable {n r k h : ℕ} {L : Square n} {S : Finset (Cell n)} {D : Finset (Entry (r*n))}

def used (D : Finset (Entry (r*n))) (i : Fin 3) (x : Fin n) : Finset (Fin r) :=
  (D.filter fun e => base (axis i e) = x).image fun e => slot (axis i e)

theorem used_le (hd : D ∈ simple L r k) (i : Fin 3) (x : Fin n) :
    (used D i x).card ≤ degree L (D.image cell) i x := by
  obtain ⟨hl,hi⟩ := mem_simple.mp hd
  let A := D.filter (fun e => base (axis i e) = x)
  have he : A.image cell ⊆ (D.image cell).filter (fun c => label L i c = x) := by
    intro c hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_image_of_mem _ he,
      (base_axis ((mem_lift.mp hl).2.2 _ he) i).symm.trans hx⟩
  have hc : (A.image cell).card = A.card := card_image_of_injOn (hi.mono (filter_subset _ _))
  exact card_image_le.trans (hc.ge.trans (card_le_card he))

theorem avoids {a : Fin r} {i : Fin 3} {x : Fin n} (ha : a ∉ used D i x)
    {e : Entry (r*n)} (he : e ∈ D) : axis i e ≠ copies n r (a,x) := by
  intro h
  apply ha
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,by simp [h]⟩,by simp [h]⟩

abbrev Choice (n r : ℕ) := Fin 3 × Fin n × Fin r × Fin r

def bucket (L : Square n) (r k : ℕ) (u : Choice n r) :=
  (lifted L r k).filter (fun D => u.2.2.1 ≠ u.2.2.2 ∧
     D ∈ avoiding (r*n) k u.1 (copies n r (u.2.2.1,u.2.1)) (copies n r (u.2.2.2,u.2.1)))

def bad (L : Square n) (r k : ℕ) :=
  (simple L r k).filter fun D => cost L r (D.image cell) ≠ 1

theorem cover (L : Square n) (r k : ℕ) :
    bad L r k ⊆ univ.biUnion (bucket L r k) := by
  intro D hD
  obtain ⟨hd,hc⟩ := mem_filter.mp hD
  obtain ⟨i,x,hx⟩ := large_deficit hc
  have hh : 1 < (univ \ used D i x).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := used_le hd i x
    unfold deficit at hx
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hh
  have hl := (mem_simple.mp hd).1
  refine mem_biUnion.mpr ⟨(i,x,a,b),mem_univ _,mem_filter.mpr ⟨hl,hab,?_⟩⟩
  refine mem_filter.mpr ⟨(mem_filter.mp hl).1,fun e he => ?_⟩
  exact ⟨avoids (mem_sdiff.mp ha).2 he,avoids (mem_sdiff.mp hb).2 he⟩

end Deficits

end

end LatinPlexes
