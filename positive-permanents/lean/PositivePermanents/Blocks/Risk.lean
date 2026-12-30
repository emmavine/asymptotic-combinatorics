module

public import PositivePermanents.Blocks.Probability

@[expose] public section

/-! Control of a block from its total risk of a nonzero outcome. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {p : I → G → ℝ} {f : G → ℝ} {J B : Finset I} {Q : ℕ} {τ δ : ℝ}

def risk (f : G → ℝ) : ℝ := 1 - f 0

def choices (f : G → ℝ) (τ : ℝ) := univ.filter (fun y => τ ≤ f y)

@[simp] theorem mem_choices {z : G} : z ∈ choices f τ ↔ τ ≤ f z := by simp [choices]

theorem prob_nonneg (hf : Sampling univ f) (z : G) : 0 ≤ f z := hf.nonneg z (mem_univ _)

theorem prob_le_one (hf : Sampling univ f) (z : G) : f z ≤ 1 :=
  (single_le_sum hf.nonneg (mem_univ z)).trans_eq hf.total

theorem risk_nonneg (hf : Sampling univ f) : 0 ≤ risk f := sub_nonneg.mpr (prob_le_one hf 0)

theorem risk_sum (hf : Sampling univ f) : ∑ z ∈ univ.erase 0, f z = risk f := by
  rw [risk,← hf.total,← add_sum_erase univ f (mem_univ 0),add_sub_cancel_left]

theorem prob_le_risk (hf : Sampling univ f) {z : G} (h : z ≠ 0) : f z ≤ risk f := by
  rw [← risk_sum hf]
  exact single_le_sum (fun y _ => prob_nonneg hf y) (mem_erase.mpr ⟨h,mem_univ _⟩)

theorem choices_nonempty (hf : Sampling univ f) (hq : Fintype.card G ≤ Q)
    (ht : 0 < τ) (hs : Q*τ < 1) : (choices f τ).Nonempty := by
  by_contra hb
  have he (z : G) : f z ≤ τ := le_of_not_ge (fun h => hb ⟨z,mem_choices.mpr h⟩)
  have hu := sum_le_sum (s:=univ) (fun z _ => he z)
  rw [hf.total,sum_const,nsmul_eq_mul,card_univ] at hu
  exact not_lt.mpr (hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) ht.le)) hs

theorem choices_rich (hf : Sampling univ f) (hq : Fintype.card G ≤ Q)
    (ht : 0 < τ) (hz : τ ≤ f 0) (hr : Q*τ ≤ risk f) :
    1 < (choices f τ).card := by
  by_contra! h
  have he (z : G) (hz' : z ∈ univ.erase (0:G)) : f z ≤ τ := by
    apply le_of_not_ge
    intro ht'
    exact (mem_erase.mp hz').1 (card_le_one.mp h z (mem_choices.mpr ht') 0 (mem_choices.mpr hz))
  have hu := sum_le_sum he
  rw [risk_sum hf,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ] at hu
  have hp := Fintype.card_pos (α:=G)
  exact (not_lt.mpr (hr.trans hu)) (mul_lt_mul_of_pos_right (by exact_mod_cast
    (show Fintype.card G - 1 < Q by omega)) ht)

theorem block_term (hp : ∀ i, Sampling univ (p i)) (h : B ⊆ J) (x y : G) :
    block p B x * block p (J \ B) y ≤ block p J (x+y) := by
  rw [block_split p h (x+y)]
  refine le_trans ?_ (single_le_sum (f:=fun a => block p B a * block p (J \ B) (x+y-a))
    (fun a _ => mul_nonneg (prob_nonneg (block_sample hp _) _) (prob_nonneg (block_sample hp _) _))
    (mem_univ x))
  rw [add_sub_cancel_left]

theorem insert_bounds (hp : ∀ i, Sampling univ (p i)) {i : I} (hi : i ∉ J) :
    p i 0 * block p J 0 ≤ block p (insert i J) 0 ∧
    block p (insert i J) 0 ≤ p i 0 * block p J 0 + risk (p i) * risk (block p J) := by
  rw [block_insert p hi,← add_sum_erase _ (fun x => p i x * block p J (0-x)) (mem_univ 0),
    sub_zero]
  have hs := block_sample hp J
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun x _ =>
      mul_nonneg (prob_nonneg (hp i) _) (prob_nonneg hs _))
  apply add_le_add_right
  rw [← risk_sum (hp i),sum_mul]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (prob_le_risk hs (by simpa using (mem_erase.mp hx).1)) (prob_nonneg (hp i) _)

theorem block_risk (hp : ∀ i, Sampling univ (p i)) (J : Finset I) :
    risk (block p J) ≤ ∑ i ∈ J, risk (p i) ∧
    (∑ i ∈ J, risk (p i)) * (1 - ∑ i ∈ J, risk (p i)) ≤ risk (block p J) := by
  induction J using Finset.induction_on with
  | empty => simp [risk]
  | @insert i J hi ih =>
    rw [sum_insert hi]
    let t := ∑ j ∈ J, risk (p j)
    let b := risk (p i)
    let u := risk (block p J)
    have hb : 0 ≤ b := risk_nonneg (hp i)
    have hu : 0 ≤ u := risk_nonneg (block_sample hp J)
    have he : block p J 0 = 1-u := by simp [u,risk]
    have hi' : p i 0 = 1-b := by simp [b,risk]
    obtain ⟨hl,hh⟩ := insert_bounds hp hi
    rw [he,hi'] at hl hh
    change u ≤ t ∧ t * (1-t) ≤ u at ih
    change 1 - block p (insert i J) 0 ≤ b + t ∧
      (b+t)*(1-(b+t)) ≤ 1 - block p (insert i J) 0
    constructor
    · nlinarith only [ih.1,hl,mul_nonneg hb hu]
    change block p (insert i J) 0 ≤ (1-b)*(1-u)+b*u at hh
    have hu' : 0 ≤ 1-b := hi' ▸ prob_nonneg (hp i) 0
    nlinarith only [hh,mul_le_mul_of_nonneg_left ih.2 hu',
      mul_le_mul_of_nonneg_left ih.1 hb,mul_nonneg hb (sq_nonneg t),sq_nonneg b]

theorem rich_block (hp : ∀ i, Sampling univ (p i)) (hq : Fintype.card G ≤ Q)
    (ht : 0 < τ) (hs : τ ≤ 1/2)
    (hl : 2*(Q*τ) ≤ ∑ i ∈ B, risk (p i)) (hu : ∑ i ∈ B, risk (p i) ≤ 1/2) :
    1 < (choices (block p B) τ).card := by
  obtain ⟨ha,hb⟩ := block_risk hp B
  apply choices_rich (block_sample hp _) hq ht
  · change 1 - block p B 0 ≤ ∑ i ∈ B, risk (p i) at ha
    linarith
  have hn : 0 ≤ ∑ i ∈ B, risk (p i) := sum_nonneg fun i _ => risk_nonneg (hp i)
  exact le_trans (by nlinarith only [hl,mul_le_mul_of_nonneg_left hu hn]) hb

/-- A minimal subset crossing the lower threshold has overshoot at most one summand. -/
theorem take_block {t : I → ℝ} (hd : 0 < δ)
    (h : 2*δ ≤ ∑ i ∈ J, t i) (hs : ∀ i ∈ J, t i ≤ δ) :
    ∃ B ⊆ J, 2*δ ≤ ∑ i ∈ B, t i ∧ ∑ i ∈ B, t i ≤ 3*δ := by
  let V := J.powerset.filter fun B => 2*δ ≤ ∑ i ∈ B, t i
  obtain ⟨B,hB,hb⟩ := exists_min_image V card ⟨J,mem_filter.mpr ⟨mem_powerset.mpr
    (Subset.refl _),h⟩⟩
  obtain ⟨hu,hl⟩ := mem_filter.mp hB
  have hsub := mem_powerset.mp hu
  refine ⟨B,hsub,hl,?_⟩
  obtain ⟨i,hi⟩ : B.Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty.mp h',sum_empty] at hl
    linarith
  have he : ∑ j ∈ B.erase i, t j < 2*δ := by
    by_contra! h'
    exact (not_lt.mpr (hb _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset i B).trans hsub),h'⟩))) (card_erase_lt_of_mem hi)
  rw [← add_sum_erase B t hi]
  linarith [hs i (hsub hi)]

end

end PositivePermanents.Blocks
