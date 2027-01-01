module

public import SteinerMatchings.Budget.Defect

@[expose] public section

/-! Scaling and compression of the defect, uniformly over the deleted set. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows

namespace Budget

variable {d n r R N k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {β H τ : ℝ}

def ratio (n R : ℕ) (H β τ : ℝ) :=
  H^6 * (8*n*τ + R) / (n*β)

def light (R : ℕ) (H β τ : ℝ) (D : Finset (Fin n)) (v : Vec (Fin n)) (i : Fin n) :=
  Sectors.deviation D v i / (2 + ratio n R H β τ)

structure Valid (w : Table (r+2) n) (v : Vec (Fin n)) (R N : ℕ) (β H : ℝ)
    (D : Finset (Fin n)) : Prop where
  data : Matrices.Data w v
  deleted : D.card ≤ R
  positive : 0 < N
  scale : β = Scalar.scale (r+2) R n N
  ready : Scalar.Ready (r+2) H β (1-value w v)

theorem Valid.dimension (g : Valid w v R N β H D) : 4 ≤ r+2 := by
  have := g.data.dim
  omega

theorem Valid.moment (g : Valid w v R N β H D) :
    SmallScale n (((r+2)+R)*N) β := by
  have hh := g.positive
  refine ⟨g.data.order,by positivity,?_,g.ready.tiny,?_⟩
  · rw [g.scale]; exact positive_scale g.dimension g.data.order hh
  · rw [g.scale]; exact scale_eq g.data.order

theorem Valid.rate (g : Valid w v R N β H D) :
    H^6 * β ≤ 1 :=
  (allowance g.dimension g.moment.pos g.ready (le_refl 1) g.ready.one
    (fun _ : (1:ℕ) = 1 => rfl)).small

theorem Valid.rpos (g : Valid w v R N β H D) :
    0 ≤ ratio n R H β (1-value w v) := by
  have hp := sub_nonneg.mpr g.data.le
  have hb := g.moment.pos
  unfold ratio
  positivity

theorem Valid.funds (g : Valid w v R N β H D) :
    Exposure.Funds (r+2) n N β H (light R H β (1-value w v) D v) where
  pos := g.moment.pos
  one := one_le_pow₀ g.ready.one
  small := g.rate
  nonneg i := div_nonneg (dev_nonneg _ _ _) (add_nonneg (by norm_num) g.rpos)
  bound i := by
    rw [light,div_le_iff₀ (add_pos_of_pos_of_nonneg (by norm_num) g.rpos)]
    linarith [dev_le g.data D i,g.rpos]
  dim := g.dimension
  order := g.data.order
  size := g.positive
  scale := by
    have hp := g.moment.pos
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm (n:ℝ),g.moment.square,
      ← Nat.cast_mul]
    exact_mod_cast Nat.mul_le_mul_right N (Nat.le_add_right (r+2) R)
  mean := by
    have hn := g.data.order
    have hb := g.moment.pos
    unfold light
    rw [← sum_div,← mul_div_assoc,div_le_iff₀ (add_pos_of_pos_of_nonneg (by norm_num) g.rpos)]
    refine (mul_le_mul_of_nonneg_left (dev_sum g.data g.deleted) (by positivity)).trans ?_
    rw [mul_add ((n:ℝ)*β),ratio,mul_div_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)

end Budget

end

end SteinerMatchings
