module

public import ArrayPermanents.Profiles.Principal
public import SteinerMatchings.Budget.Choices

@[expose] public section

/-! An admissible charge on the disjoint union of the parts. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged Profiles
open NearTransversals (SmallScale)
open SteinerMatchings.Budget (ratio amount damp)

namespace Charges

variable {d n k j l N : ℕ} {w : Weights d n} {u : Bundle d n} {β H : ℝ}

def loss (w : Weights d n) (u : Bundle d n) := 1-level w (lift u)

def dev (u : Bundle d n) (y : Fin (d*n)) :=
  NearTransversals.Words.defect (lift u (finProdFinEquiv.symm y))

def light (w : Weights d n) (u : Bundle d n) (β H : ℝ) (y : Fin (d*n)) :=
  dev u y / (2 + ratio n 0 H β (loss w u))

structure Valid (w : Weights d n) (u : Bundle d n) (N : ℕ) (β H : ℝ) : Prop where
  data : Data w u
  positive : 0 < N
  scale : β = Scalar.scale d 0 n N
  ready : Scalar.Ready d H β (loss w u)

theorem loss_nonneg (h : Data w u) : 0 ≤ loss w u := sub_nonneg.mpr h.frame.le

theorem dev_tag (u : Bundle d n) (i : Fin d) (t : Fin n) :
    dev u (tag i t) = Sectors.deviation ∅ (u i) t := by
  simp [dev,tag,Sectors.deviation,lift,Directions.scaled]

theorem dev_nonneg (u : Bundle d n) (y : Fin (d*n)) : 0 ≤ dev u y := abs_nonneg _

theorem dev_le (h : Data w u) (y : Fin (d*n)) : dev u y ≤ 3 :=
  NearTransversals.Words.defect_le (sup_two h.frame _)

theorem dev_sum (h : Data w u) :
    ∑ y, dev u y ≤ d*(8*n*loss w u) := by
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  have ht := sum_le_sum (s := univ) (fun i _ => h.frame.loss i)
  simpa only [dev,Equiv.symm_apply_apply,NearTransversals.Words.defect,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,loss] using ht

theorem Valid.moment (g : Valid w u N β H) : SmallScale n (d*N) β := by
  have hd := g.data.dim
  have hn := g.data.frame.size
  have hp := g.positive
  refine ⟨hn,Nat.mul_pos (by omega) hp,?_,g.ready.tiny,?_⟩
  · rw [g.scale]; exact Budget.positive_scale hd hn hp
  · rw [g.scale]; exact Budget.scale_eq hn

theorem Valid.rate (g : Valid w u N β H) :
    H^6 * β ≤ 1 :=
  (Budget.allowance g.data.dim g.moment.pos g.ready (le_refl 1) g.ready.one
    (fun _ : (1:ℕ) = 1 => rfl)).small

theorem Valid.rpos (g : Valid w u N β H) : 0 ≤ ratio n 0 H β (loss w u) := by
  have hp := loss_nonneg g.data
  have hb := g.moment.pos
  unfold ratio
  positivity

theorem Valid.funds (g : Valid w u N β H) :
    Exposure.Funds d (d*n) N β H (light w u β H) where
  pos := g.moment.pos
  one := one_le_pow₀ g.ready.one
  small := g.rate
  nonneg i := div_nonneg (dev_nonneg _ _) (add_nonneg (by norm_num) g.rpos)
  bound i := by
    rw [light,div_le_iff₀ (add_pos_of_pos_of_nonneg (by norm_num) g.rpos)]
    linarith [dev_le g.data i,g.rpos]
  dim := g.data.dim
  order := Nat.mul_pos (by have := g.data.dim; omega) g.data.frame.size
  size := g.positive
  scale := by
    have hp := g.moment.pos
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← Nat.cast_mul,
      ← g.moment.square,mul_comm]
    have he : n ≤ d*n := Nat.le_mul_of_pos_left n (by have := g.data.dim; omega)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (sq_nonneg _)
  mean := by
    have hn := g.data.frame.size
    have hb := g.moment.pos
    unfold light
    rw [← sum_div,← mul_div_assoc,div_le_iff₀ (add_pos_of_pos_of_nonneg (by norm_num) g.rpos)]
    refine (mul_le_mul_of_nonneg_left (dev_sum g.data) (by positivity)).trans ?_
    rw [mul_add (((d*n:ℕ):ℝ)*β)]
    refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
    rw [Nat.cast_mul,mul_assoc (d:ℝ) n β,ratio,← mul_assoc, Nat.cast_zero,add_zero]
    field_simp

end Charges

end

end ArrayPermanents
