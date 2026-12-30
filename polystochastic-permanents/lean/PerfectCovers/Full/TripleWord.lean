module

public import PerfectCovers.Full.TwinMass
public import NearTransversals.ScaledStationary

@[expose] public section

/-! Converting multiplicities of letters into products over triples. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {w : Array3 n}

variable {v : I → Box n} {a : Point n}

theorem tri_card (v : I → Box n) (i : I) : (tri v i).card = 3 := by
  simp [tri]

theorem tri_ordinary (v : I → Box n) : ThreeRows (tri v) :=
  fun i => ⟨show (1:ℕ) ≤ 3 by decide, le_rfl,Or.inl (tri_card v i)⟩

theorem tri_counts (v : I → Box n) (x : Coord n) :
    counts (tri v) x = (owners (tri v) x).card := by
  simp only [counts,Reveal.multiplicity,copies,Repeated,tri_card,show (3:ℕ) ≠ 1 by decide,
    and_false,if_false,sum_const,smul_eq_mul,mul_one]

theorem tri_twice (hp : paired v) (x : Coord n) (hx : x ∈ present (counts (tri v))) :
    counts (tri v) x = 2 := by
  have he := mem_present.mp hx
  rw [tri_counts] at he ⊢
  obtain ⟨i,hi⟩ := card_pos.mp he
  rw [(hp i).owner (mem_owners.mp hi)]
  exact (hp i).two

theorem tri_product (a : Point n) (v : I → Box n) :
    (∏ x, a x ^ counts (tri v) x) = ∏ i, boxProd a (v i) := by
  have hx (x : Coord n) : a x ^ counts (tri v) x = ∏ i, if x ∈ tri v i then a x else 1 := by
    rw [tri_counts,← prod_const,owners,prod_filter]
  simp only [hx]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,tri,tagged,prod_image (by
    intro j _ k _ hj
    exact congrArg Prod.fst hj)]
  rfl

theorem tri_defects (a : Point n) (v : I → Box n) :
    (∑ x ∈ present (counts (tri v)), defects a x) ≤ ∑ i, ∑ b, defects a (b,v i b) := by
  have hu (i : I) : (∑ b, defects a (b,v i b)) =
      ∑ x, if x ∈ tri v i then defects a x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,tri,tagged,sum_image (by
      intro j _ k _ hj
      exact congrArg Prod.fst hj)]
  simp only [hu]
  rw [sum_comm]
  have hpos (x : Coord n) (i : I) : (0:ℝ) ≤ if x ∈ tri v i then defects a x else 0 := by
    split
    · exact abs_nonneg _
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (present (counts (tri v))))
    (fun x _ _ => sum_nonneg fun i _ => hpos x i))
  refine sum_le_sum fun x hx => ?_
  have he := mem_present.mp hx
  rw [tri_counts] at he
  obtain ⟨i,hi⟩ := card_pos.mp he
  refine le_trans ?_ (single_le_sum (f := fun t => if x ∈ tri v t then defects a x else 0)
    (fun t _ => hpos x t) (mem_univ i))
  rw [if_pos (mem_owners.mp hi)]

end Full

end

end PerfectCovers
