module

public import ArrayPermanents.Extrema.MarkWeights
public import ArrayPermanents.Extrema.Damping

@[expose] public section

/-! Payment of three ordinary shares and one exceptional share per cell. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open PerfectCovers.Rigidity (gap gap_nonneg norm_increment norm_gap penalty)

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {D : ℝ} {i j k : Fin d} {b : Fin d → G} {I : Finset (Fin d)}

def ordGap (w : Weights d n) (a : Labels d n G) (E : Finset (Coord d n)) (χ : AddChar G ℂ) :=
  ∑ x ∈ ordinary E, toss w x * gap χ (defect a x)

def rareGap (w : Weights d n) (a : Labels d n G) (E : Finset (Coord d n))
    (μ : Coord d n → G) (χ : AddChar G ℂ) :=
  ∑ p ∈ E, ∑ x ∈ star p, toss w x * gap χ (defect a x - μ p)

theorem Shifts.ord_share (hs : Shifts w a E μ α) (hw : Polystochastic w) (b : Fin d → G)
    (hi : I.card = 3) (χ : AddChar G ℂ) :
    (∑ g, ordWeight w (corrected a μ) b I E g * gap χ g) ≤ 3 * ordGap w a E χ := by
  let c := corrected a μ
  have he (i : Fin d) : (∑ x ∈ ordinaryMarks c b I E i, toss w x * gap χ (defect c x)) ≤
      ordGap w a E χ := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show ordinaryMarks c b I E i ⊆ ordinary E from inter_subset_right)
      (fun x _ _ => mul_nonneg (toss_nonneg hw x) (gap_nonneg _ _)))
    exact sum_le_sum fun x hx => by rw [show defect c x = _ from hs.ordinary_eq (mem_inter.mp hx).2]
  rw [ordWeight,frequency_sum]
  refine (sum_le_sum fun i _ => he i).trans_eq ?_
  rw [sum_const,hi,nsmul_eq_mul,Nat.cast_ofNat]

theorem Shifts.rare_share (hs : Shifts w a E μ α) (hw : Polystochastic w) (b : Fin d → G)
    (I : Finset (Fin d)) (χ : AddChar G ℂ) :
    (∑ g, rareWeight w (corrected a μ) b I E g * gap χ g) ≤ rareGap w a E μ χ := by
  let c := corrected a μ
  let S := rareMarks c b I E
  let T := fun p => star p ∩ ordinary (E.erase p)
  let f := fun x => toss w x * gap χ (defect c x)
  have hd : (I : Set (Fin d)).PairwiseDisjoint S := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun x hx hy => hij
      (retained_unique (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 hj (mem_sdiff.mp hy).1)
  have he (x : Cell d n) (hx : x ∈ I.biUnion S) : ∃ p ∈ E, x ∈ T p := by
    obtain ⟨i,_,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx'
    obtain ⟨p,hp,hx''⟩ := outside_star hv
    exact ⟨p,hp,mem_inter.mpr ⟨hx'',retained_single hu hp hx''⟩⟩
  rw [rareWeight,frequency_sum]
  change ∑ i ∈ I, ∑ x ∈ S i, f x ≤ _
  rw [← sum_biUnion hd]
  refine (union_bound f (fun x => mul_nonneg (toss_nonneg hw x) (gap_nonneg _ _)) _ _ _ he).trans ?_
  refine sum_le_sum fun p _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show T p ⊆ star p from inter_subset_left)
    (fun x _ _ => mul_nonneg (toss_nonneg hw x) (gap_nonneg _ _)))
  exact sum_le_sum fun x hx => by
    rw [show f x = toss w x * gap χ (defect (corrected a μ) x) from rfl,
      hs.singleton_eq (mem_inter.mp hx).1 (mem_inter.mp hx).2]

theorem Shifts.allocation (hs : Shifts w a E μ α) (hw : Polystochastic w) (b : Fin d → G)
    (hi : I.card = 3) (χ : AddChar G ℂ) :
    PerfectCovers.Rigidity.penalty (PerfectCovers.Rigidity.weight (ordWeight w (corrected a μ) b I E)
      (rareWeight w (corrected a μ) b I E)) χ ≤
      99/100*ordGap w a E χ + 1/2*rareGap w a E μ χ := by
  simp only [PerfectCovers.Rigidity.penalty,PerfectCovers.Rigidity.weight,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  linarith only [hs.ord_share hw b hi χ,hs.rare_share hw b I χ]

end

end ArrayPermanents.Extrema
