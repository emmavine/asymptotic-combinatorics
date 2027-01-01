module

public import PlexMaximum.Rigidity.Correction
public import PerfectCovers.Rigidity.Reconstruction

@[expose] public section

/-! Use scaled balance to reconstruct an admissible table at the given degree.
The edit count is adapted from PerfectCovers.Rigidity.Reconstruction. -/

namespace PlexMaximum.Rigidity

open Finset
open NearTransversals (Cell Coord Square IsLatin)
open PerfectCovers.Rigidity
open PerfectCovers.Half
open scoped Classical ComplexConjugate

noncomputable section

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

/-- In a finite abelian group the sum of all elements is killed by two.
The total of the three corrected parts is therefore the total of one part. -/
theorem scaled_label_balance {k : ℕ} (hbal : k • (∑ v, b v) = 0)
    (r : Regular L b) (hQ : Fintype.card G ≤ n) : k • (∑ x, r.equiv hQ 0 x) = 0 := by
  have he (i) : ∑ x, b (i,x) = ∑ g : G, g := (r.equiv hQ i).sum_comp id
  have ht := PerfectCovers.Groups.total_twice G
  rw [two_nsmul] at ht
  rw [Fintype.sum_prod_type,Fin.sum_univ_three,he,he,he,ht,zero_add] at hbal
  have hs : ∑ x, r.equiv hQ 0 x = ∑ g : G, g := (r.equiv hQ 0).sum_comp id
  rw [hs]
  exact hbal

theorem repair_count (d : Bounds L a E C δ) (u : Profile L a E δ μ)
    (A : Square n) (he : ∀ p : Cell n, defect L (a-μ) p = 0 → L p.1 p.2 = A p.1 p.2) :
    (PerfectCovers.editDistance L A:ℝ) ≤ (2*C+1)*n := by
  have hs : PerfectCovers.editSet L A ⊆ badCells L a ∪ E.biUnion (cells L) := by
    intro p hp
    by_cases h : p ∈ ordinary L E
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro heq
      exact (mem_filter.mp hp).2 (he p ((ordinary_after u h).trans heq))
    exact mem_union_right _ (mem_biUnion.mpr (outside_star h))
  have hb : (E.biUnion (cells L)).card ≤ C*n :=
    (card_biUnion_le_card_mul E _ n (fun v _ => (card_cells d.latin v).le)).trans
      (Nat.mul_le_mul_right _ d.bound)
  have hc : PerfectCovers.editDistance L A ≤ C*n + C*n :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add d.total hb))
  exact_mod_cast (show PerfectCovers.editDistance L A ≤ (2*C+1)*n by rw [add_mul,one_mul,mul_assoc]; omega)

theorem rebuild (k : ℕ) : Rebuild k := by
  intro n G _ _ L a μ E C δ d u hbal r hQ
  let e := r.equiv hQ
  let c := (e 2).trans (Equiv.neg G)
  let A : Square n := fun i j => c.symm (e 0 i + e 1 j)
  have he (i j) : c (A i j) = e 0 i + e 1 j := c.apply_symm_apply _
  refine ⟨A,⟨G,inferInstance,e 0,e 1,c,he,scaled_label_balance hbal r hQ⟩,repair_count d u A ?_⟩
  intro p hp
  apply c.injective
  rw [he]
  rw [defect,Fin.sum_univ_three] at hp
  exact (eq_neg_of_add_eq_zero_left hp).symm

end

end PlexMaximum.Rigidity
