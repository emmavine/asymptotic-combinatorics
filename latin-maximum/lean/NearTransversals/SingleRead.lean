module

public import NearTransversals.SingleWord

@[expose] public section

/-! Exact projection of a profile, with zero weights excluded before using the row shapes. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Reveal

variable {n : ℕ} {u a : Point n} {I : Type*} [Fintype I] [DecidableEq I] {E : System n}
    {lam : ℝ} {K : I → Kind} {v : I → Box n}

theorem shape_weight (hE : IsSteiner E) (t : Kind) {b : Box n}
    (h : Kind.weight (incidence E) a lam t b ≠ 0) : Shape t.places.card (letters t.places b) := by
  cases t with
  | triple =>
    rw [Kind.triple_card]
    exact triple_shape hE (show probability (incidence E) b ≠ 0 by simpa [Kind.weight] using h)
  | pair i => exact small_shape (Kind.pair i).nonempty (by simp) b
  | free i => exact small_shape (Kind.free i).nonempty (by simp) b

theorem ordinary_weight (hE : IsSteiner E)
    (h : ∏ j, Kind.weight (incidence E) a lam (K j) (v j) ≠ 0) :
    Ordinary (arity K) (supports K v) := by
  intro i
  exact shape_weight hE (K i) (fun he => h (prod_eq_zero (mem_univ i) he))

theorem read_row (hE : IsSteiner E) (hn : 0 < n) (u : Point n) (lam : ℝ) (K : I → Kind)
    (hp : (slots K).card ≤ n) :
    reading (rowPoly (incidence E) u lam K) = mean (incidence E) (scaled u) lam K := by
  unfold rowPoly
  rw [reading_sum _ (word u K) _ (fun _ _ => word_poly _ _ _),mean]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : ∏ j, Kind.weight (incidence E) (scaled u) lam (K j) (v j) = 0
  · rw [hv,zero_mul,zero_mul]
  · rw [read_word hn u K v hp (ordinary_weight hE hv)]

theorem sector_row (hE : IsSteiner E) (hn : 0 < n) (hu : UnitBlocks u) (h : Uniform u)
    (lam : ℝ) (K : I → Kind) (α : ℝ) (ha : ⌊α*n⌋₊ ≤ n) :
    pair (rowPoly (incidence E) u lam K) (projected α u) =
      if (slots K).card ≤ ⌊α*n⌋₊ then mean (incidence E) (scaled u) lam K else 0 := by
  rw [read_degree α hu h (row_poly _ _ _ _) (row_degree hu h _ _ _)]
  split
  · exact read_row hE hn _ _ _ (le_trans ‹_› ha)
  · rfl

theorem Uniform.rem (h : Uniform u) (z : Plane n) :
    Uniform (remainder u (repeatPoint z)) := by
  intro i j x
  simp only [remainder,perp,Pi.sub_apply,parallelPart,block,repeatPoint,h i j x,
    h.overlap_eq (uniform_repeat z) i j]

theorem row_product (h : Uniform u) (w : Array3 n) (lam : ℝ) (K : I → Kind) (z : Plane n) :
    rowPoly w u lam K z =
      (∏ j, (K j).eval w (scaled u) lam (remainder u (repeatPoint z))) *
        overlap u (repeatPoint z) 0 ^ (n-(slots K).card) := by
  simp only [rowPoly,Kind.eval,Fintype.prod_sum,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [word,prod_mul_distrib,← mul_assoc]
  congr 2
  rw [slots,prod_filter,Fintype.prod_prod_type]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_filter]
  simp only [filter_mem_eq_inter,univ_inter,readSlot]
  exact prod_congr rfl fun i _ => h.rem z 0 i _

end

end NearTransversals.OneBlock
