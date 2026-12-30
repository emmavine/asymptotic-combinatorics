module

public import PositivePermanents.Blocks.Selection

@[expose] public section

/-! Conditional replacement of labels at a selected set of letters. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open PerfectCovers.Rigidity (series)

variable {G : Type} [AddCommGroup G] [Fintype G]
  {d n Q L : ℕ} {a : Labels d n G} {w : Weights d n} {E F : Finset (Coord d n)}
  {α τ : ℝ} {S : Finset G} {v : Coord d n}

def reflectAt (c : G) : G ≃ G where
  toFun := fun x => c-x
  invFun := fun x => c-x
  left_inv := sub_sub_cancel c
  right_inv := sub_sub_cancel c

def replacement (w : Weights d n) (a : Labels d n G) (F : Finset (Coord d n))
    (v : Coord d n) (y : G) : ℝ :=
  if v ∈ F then letter w a v (a v.1 v.2-y) else if a v.1 v.2 = y then 1 else 0

def allowed (w : Weights d n) (a : Labels d n G) (F : Finset (Coord d n))
    (τ : ℝ) (v : Coord d n) := choices (replacement w a F v) τ

theorem replacement_sample (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (F : Finset (Coord d n)) (v : Coord d n) :
    Sampling univ (replacement w a F v) := by
  by_cases hv : v ∈ F
  · have hs := letter_sample hd hn hw a v
    constructor
    · intro y _
      rw [replacement,if_pos hv]
      exact prob_nonneg hs _
    simp only [replacement,if_pos hv]
    exact (Equiv.sum_comp (reflectAt (a v.1 v.2)) (letter w a v)).trans hs.total
  constructor
  · intro y _
    rw [replacement,if_neg hv]
    split <;> norm_num
  simp [replacement,hv]

theorem replacement_series (w : Weights d n) (a : Labels d n G) (F : Finset (Coord d n))
    (v : Coord d n) (χ : AddChar G ℂ) :
    series (replacement w a F v) χ =
      if v ∈ F then ∑ x ∈ star v, (toss w x:ℂ) * χ (a v.1 v.2-defect a x)
      else χ (a v.1 v.2) := by
  by_cases hv : v ∈ F
  · rw [series,← Equiv.sum_comp (reflectAt (a v.1 v.2)),if_pos hv]
    simp only [reflectAt,Equiv.coe_fn_mk,replacement,if_pos hv,sub_sub_cancel,
      letter,imageLaw,Complex.ofReal_sum,sum_mul]
    rw [sum_comm]
    simp [apply_ite Complex.ofReal,ite_mul]
  simp [series,replacement,hv,apply_ite Complex.ofReal,ite_mul]

theorem mem_allowed (hv : v ∈ F) {y : G} : y ∈ allowed w a F τ v ↔
    a v.1 v.2-y ∈ choices (letter w a v) τ := by
  simp [allowed,replacement,hv]

theorem card_allowed (hv : v ∈ F) (w : Weights d n) (a : Labels d n G) (τ : ℝ) :
    (allowed w a F τ v).card = (choices (letter w a v) τ).card := by
  let e := reflectAt (a v.1 v.2)
  have he : allowed w a F τ v = (choices (letter w a v) τ).image e := by
    ext y
    rw [mem_allowed hv,mem_image]
    constructor
    · exact fun h => ⟨_,h,sub_sub_cancel _ _⟩
    rintro ⟨x,hx,rfl⟩
    simpa [e,reflectAt] using hx
  rw [he,card_image_of_injective _ e.injective]

theorem fixed_allowed (hv : v ∉ F) (ht : 0 < τ) (hu : τ ≤ 1) (w : Weights d n)
    (a : Labels d n G) : allowed w a F τ v = {a v.1 v.2} := by
  ext y
  by_cases h : a v.1 v.2 = y
  · simp [allowed,replacement,hv,h,hu]
  simp [allowed,replacement,hv,h,Ne.symm h,ht.not_ge]

theorem Selection.flexibility (hs : Selection w a F S Q L τ) (ht : 0 < τ) (hu : τ ≤ 1) :
    2 + (∑ v, flex (allowed w a F τ v)) ≤ 2*Fintype.card G := by
  have he : ∑ v, flex (allowed w a F τ v) = ∑ v ∈ F, flex (choices (letter w a v) τ) := by
    rw [← sum_subset (f:=fun v => flex (allowed w a F τ v)) (subset_univ F) (by
      intro v _ hv
      simp [fixed_allowed hv ht hu,flex])]
    refine sum_congr rfl fun v hv => ?_
    rw [flex,card_allowed hv]
    rfl
  rw [he]
  exact hs.capacity

theorem Selection.balance_mem (hs : Selection w a F S Q L τ) (ht : 0 < τ) (hu : τ ≤ 1)
    {b : Labels d n G} (hb : ∀ i t, b i t ∈ allowed w a F τ (i,t))
    (hz : balance b = 0) : balance a ∈ S := by
  let z (v : Coord d n) := a v.1 v.2 - b v.1 v.2
  have he : ∑ v ∈ F, z v = balance a := by
    rw [sum_subset (subset_univ F) (by
      intro v _ hv
      have hh : b v.1 v.2 ∈ allowed w a F τ v := hb v.1 v.2
      rw [fixed_allowed hv ht hu,mem_singleton] at hh
      exact sub_eq_zero.mpr hh.symm)]
    unfold z
    rw [sum_sub_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
    change balance a - balance b = balance a
    rw [hz,sub_zero]
  rw [← he]
  exact hs.realize z fun v hv => (mem_allowed hv).mp (hb _ _)

end

end PositivePermanents.Blocks
