module

public import ArrayPermanents.Extrema.Independent

@[expose] public section

/-! Fourier and elementary probability identities for finite independent blocks. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open PerfectCovers.Rigidity (series series_projection mass mass_empty)

variable {G H I X : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  {S : Finset X} {t : X → ℝ} {J B : Finset I} {p : I → G → ℝ}

/-- The distribution of a function evaluated at a finite random choice. -/
def imageLaw (S : Finset X) (t : X → ℝ) (f : X → G) (y : G) : ℝ :=
  ∑ x ∈ S, if f x = y then t x else 0

theorem image_sample (ht : Sampling S t) (f : X → G) : Sampling univ (imageLaw S t f) := by
  constructor
  · intro y _
    refine sum_nonneg fun x hx => ?_
    split
    · exact ht.nonneg _ hx
    exact le_rfl
  unfold imageLaw
  rw [sum_comm]
  simpa using ht.total

theorem image_expect (S : Finset X) (t : X → ℝ) (f : X → G) (u : G → ℝ) :
    ∑ y, imageLaw S t f y * u y = ∑ x ∈ S, t x * u (f x) := by
  simp only [imageLaw,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem image_series (S : Finset X) (t : X → ℝ) (f : X → G) (χ : AddChar G ℂ) :
    series (imageLaw S t f) χ = transform S t f χ := by
  simp only [series,imageLaw,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  simp [transform,apply_ite Complex.ofReal,ite_mul]

theorem mass_series (f : G → ℝ) : mass (series f) = f := by
  funext x
  rw [mass,sum_congr rfl (fun χ _ => mul_comm _ (series f χ)),series_projection]
  simp [show (Fintype.card G:ℝ) ≠ 0 by positivity]

theorem series_injective : Function.Injective (series (G:=G)) :=
  Function.LeftInverse.injective mass_series

theorem image_zero (ht : Sampling S t) (f : X → G) :
    1 - imageLaw S t f 0 = miss S t f 0 := by
  rw [← ht.total,imageLaw,miss,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : f x = 0 <;> simp [h]

/-- Distribution of the sum over a finite block of indices. -/
def block (p : I → G → ℝ) (J : Finset I) : G → ℝ :=
  mass (fun χ => ∏ i ∈ J, series (p i) χ)

@[simp] theorem block_empty (p : I → G → ℝ) (z : G) :
    block p ∅ z = if z = 0 then 1 else 0 := by
  simpa only [block,prod_empty] using (mass_empty z)

@[simp] theorem block_singleton (p : I → G → ℝ) (i : I) : block p {i} = p i := by
  simpa only [block,prod_singleton] using mass_series (p i)

theorem block_insert (p : I → G → ℝ) {i : I} (hi : i ∉ J) (z : G) :
    block p (insert i J) z = ∑ x, p i x * block p J (z - x) := by
  simp only [block,prod_insert hi]
  exact mass_step univ (p i) id (fun χ => ∏ j ∈ J, series (p j) χ) z

theorem block_sample (hp : ∀ i, Sampling univ (p i)) (J : Finset I) :
    Sampling univ (block p J) := by
  induction J using Finset.induction_on with
  | empty =>
    constructor
    · intro z _; rw [block_empty]; split <;> norm_num
    simp
  | @insert i J hi ih =>
    constructor
    · intro z _
      rw [block_insert p hi]
      exact sum_nonneg fun x _ => mul_nonneg ((hp i).nonneg x (mem_univ _))
        (ih.nonneg _ (mem_univ _))
    simp only [block_insert p hi]
    rw [sum_comm]
    have he (x : G) : ∑ z, block p J (z-x) = 1 := by
      simpa only [Equiv.coe_addRight,sub_eq_add_neg,Function.comp_apply] using
        (Equiv.sum_comp (Equiv.addRight (-x)) (block p J)).trans ih.total
    simpa only [← mul_sum,he,mul_one] using (hp i).total

theorem block_series (p : I → G → ℝ) (J : Finset I) (χ : AddChar G ℂ) :
    series (block p J) χ = ∏ i ∈ J, series (p i) χ := by
  induction J using Finset.induction_on with
  | empty => simp [series,apply_ite Complex.ofReal,ite_mul]
  | @insert i J hi ih =>
    rw [prod_insert hi,← ih,series]
    simp only [block_insert p hi,Complex.ofReal_sum,sum_mul]
    rw [sum_comm]
    conv_rhs => lhs; rw [series]
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight x) (fun z =>
      ((p i x * block p J (z-x):ℝ):ℂ) * χ z)]
    simp only [Equiv.coe_addRight,add_sub_cancel_right,χ.map_add_eq_mul,Complex.ofReal_mul,
      series,mul_sum]
    exact sum_congr rfl fun y _ => by ring

theorem block_split (p : I → G → ℝ) (h : B ⊆ J) (z : G) :
    block p J z = ∑ x, block p B x * block p (J \ B) (z-x) := by
  have he (χ : AddChar G ℂ) :
      ∏ i ∈ J, series (p i) χ =
        transform univ (block p B) id χ * ∏ i ∈ J \ B, series (p i) χ := by
    change _ = series (block p B) χ * _
    rw [block_series,mul_comm,prod_sdiff h]
  refine (congrArg (fun f => mass f z) (funext he)).trans ?_
  exact mass_step univ (block p B) id (fun χ => ∏ i ∈ J \ B, series (p i) χ) z

theorem block_map (f : G →+ H) (p : I → G → ℝ) (r : I → H → ℝ)
    (he : ∀ i (χ : AddChar H ℂ), series (r i) χ = series (p i) (χ.compAddMonoidHom f))
    (J : Finset I) :
    block r J = imageLaw univ (block p J) f := by
  apply series_injective
  funext χ
  rw [image_series,block_series]
  change _ = series (block p J) (χ.compAddMonoidHom f)
  rw [block_series]
  exact prod_congr rfl fun i _ => he i χ

end

end PositivePermanents.Blocks
