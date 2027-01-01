module

public import PerfectCovers.Rigidity.Intersection
public import PerfectCovers.Groups.Orders

@[expose] public section

/-! Three bijective parts of total sum zero determine a nearby admissible table. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

open PerfectCovers.Half

theorem Regular.bij (r : Regular L b) (hQ : Fintype.card G ≤ n) (i : Fin 3) :
    Function.Bijective (part b i) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨r.inj i,?_⟩
  exact le_antisymm (Fintype.card_le_of_injective _ (r.inj i)) (by rwa [Fintype.card_fin])

def Regular.equiv (r : Regular L b) (hQ : Fintype.card G ≤ n) (i : Fin 3) : Fin n ≃ G :=
  Equiv.ofBijective _ (r.bij hQ i)

theorem label_balance (u : Majorities L a E δ μ) (r : Regular L (a-μ))
    (hQ : Fintype.card G ≤ n) : ∑ x, r.equiv hQ 0 x = 0 := by
  have he (i) : ∑ x, (a-μ) (i,x) = ∑ g : G, g := (r.equiv hQ i).sum_comp id
  have hs : ∑ v, (a-μ) v = 0 := by
    simp only [Pi.sub_apply,sum_sub_distrib,u.balance,sub_self]
  have ht := Groups.total_twice G
  rw [two_nsmul] at ht
  rw [Fintype.sum_prod_type,Fin.sum_univ_three,he,he,he,ht,zero_add] at hs
  exact ((r.equiv hQ 0).sum_comp id).trans hs

theorem repair_size (d : Data L a E C δ) (u : Majorities L a E δ μ)
    (A : Square n) (he : ∀ p : Cell n, defect L (a-μ) p = 0 → L p.1 p.2 = A p.1 p.2) :
    (editDistance L A:ℝ) ≤ (2*C+1)*n := by
  have hs : editSet L A ⊆ badCells L a ∪ E.biUnion (cells L) := by
    intro p hp
    by_cases h : p ∈ ordinary L E
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro heq
      exact (mem_filter.mp hp).2 (he p ((defect_ordinary u h).trans heq))
    exact mem_union_right _ (mem_biUnion.mpr (outside_star h))
  have hb : (E.biUnion (cells L)).card ≤ C*n :=
    (card_biUnion_le_card_mul E _ n (fun v _ => (card_cells d.latin v).le)).trans
      (Nat.mul_le_mul_right _ d.bound)
  have hc : editDistance L A ≤ C*n + C*n :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add d.total hb))
  exact_mod_cast (show editDistance L A ≤ (2*C+1)*n by rw [add_mul,one_mul,mul_assoc]; omega)

theorem reconstruction : Reconstruction := by
  intro n G _ _ L a μ E C δ d u r hQ
  let e := r.equiv hQ
  let c := (e 2).trans (Equiv.neg G)
  let A : Square n := fun i j => c.symm (e 0 i + e 1 j)
  have he (i j) : c (A i j) = e 0 i + e 1 j := c.apply_symm_apply _
  refine ⟨A,⟨G,inferInstance,e 0,e 1,c,he,label_balance u r hQ⟩,repair_size d u A ?_⟩
  intro p hp
  apply c.injective
  rw [he]
  rw [defect,Fin.sum_univ_three] at hp
  exact (eq_neg_of_add_eq_zero_left hp).symm

end

end PerfectCovers.Rigidity
