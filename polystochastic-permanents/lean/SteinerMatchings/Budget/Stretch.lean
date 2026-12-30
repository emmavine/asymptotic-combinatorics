module

public import SteinerMatchings.Budget.Funds

@[expose] public section

/-! Undoing compression on the letters occurring once. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows

namespace Budget

variable {d n r R N k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {β H τ : ℝ}

def amount (n R : ℕ) (H β τ : ℝ) := H^6 * β * (8*n*τ + R)

theorem Valid.letter (g : Valid w v R N β H D) (i : Fin n) :
    β + Sectors.deviation D v i ≤
    (2*exp (ratio n R H β (1-value w v))) *
      (β + light R H β (1-value w v) D v i) := by
  let q := ratio n R H β (1-value w v)
  have he : 2 + q ≤ 2*exp q := by
    have := g.rpos
    change 0 ≤ q at this
    linarith [add_one_le_exp q]
  have hp : 0 < 2+q := add_pos_of_pos_of_nonneg (by norm_num) g.rpos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (g.funds.toCharge.weight i))
  rw [mul_add,light,mul_div_cancel₀ _ hp.ne']
  exact add_le_add_left (le_mul_of_one_le_left g.moment.pos.le
    (by have hh : 0 ≤ q := g.rpos; linarith)) _

theorem Valid.stretch (g : Valid w v R N β H D) {T : Finset (Fin n)}
    (ht : T.card ≤ (r+2)*N) :
    ∏ x ∈ T, (β+Sectors.deviation D v x) ≤
    (2:ℝ)^((r+2)*N) * exp (amount n R H β (1-value w v)) *
      ∏ x ∈ T, (β + light R H β (1-value w v) D v x) := by
  refine (prod_le_prod₀ (s := T) (fun x _ => add_nonneg g.moment.pos.le
    (dev_nonneg _ _ _)) (fun x _ => g.letter x)).trans ?_
  rw [prod_mul_distrib,prod_const,mul_pow,← exp_nat_mul]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun x _ => g.funds.toCharge.weight x)
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num) ht) (exp_le_exp.mpr ?_)
    (exp_pos _).le (by positivity)
  have hc : (T.card:ℝ) ≤ (((r+2+R)*N:ℕ):ℝ) := by
    exact_mod_cast ht.trans (Nat.mul_le_mul_right N (Nat.le_add_right _ _))
  refine (mul_le_mul_of_nonneg_right hc g.rpos).trans_eq ?_
  have hn := g.data.order
  have hb := g.moment.pos
  rw [← g.moment.square,ratio,amount]
  field_simp

end Budget

end

end SteinerMatchings
