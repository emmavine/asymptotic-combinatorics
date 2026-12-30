module

public import ArrayPermanents.Charges.Funds

@[expose] public section

/-! Absorbing the cost of the deviations in the power of the level. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged Profiles
open NearTransversals (SmallScale)
open SteinerMatchings.Budget (ratio amount damp)

namespace Charges

variable {d n k j l N : ℕ} {w : Weights d n} {u : Bundle d n} {β H : ℝ}

theorem Valid.letter (g : Valid w u N β H) (i : Fin (d*n)) :
    β + dev u i ≤
    (2*exp (ratio n 0 H β (loss w u))) *
      (β + light w u β H i) := by
  let q := ratio n 0 H β (loss w u)
  have he : 2 + q ≤ 2*exp q := by
    have := g.rpos
    change 0 ≤ q at this
    linarith [add_one_le_exp q]
  have hp : 0 < 2+q := add_pos_of_pos_of_nonneg (by norm_num) g.rpos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (g.funds.toCharge.weight i))
  rw [mul_add,light,mul_div_cancel₀ _ hp.ne']
  exact add_le_add_left (le_mul_of_one_le_left g.moment.pos.le
    (by have hh : 0 ≤ q := g.rpos; linarith)) _

theorem Valid.stretch (g : Valid w u N β H) {T : Finset (Fin (d*n))}
    (ht : T.card ≤ d*N) :
    ∏ x ∈ T, (β+dev u x) ≤
    (2:ℝ)^(d*N) * exp (amount n 0 H β (loss w u)) *
      ∏ x ∈ T, (β + light w u β H x) := by
  refine (prod_le_prod₀ (s := T) (fun x _ => add_nonneg g.moment.pos.le
    (dev_nonneg _ _)) (fun x _ => g.letter x)).trans ?_
  rw [prod_mul_distrib,prod_const,mul_pow,← exp_nat_mul]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun x _ => g.funds.toCharge.weight x)
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num) ht) (exp_le_exp.mpr ?_)
    (exp_pos _).le (by positivity)
  have hc : (T.card:ℝ) ≤ ((d*N:ℕ):ℝ) := by
    exact_mod_cast ht
  refine (mul_le_mul_of_nonneg_right hc g.rpos).trans_eq ?_
  have hn := g.data.frame.size
  have hb := g.moment.pos
  rw [← g.moment.square,ratio,amount]
  field_simp

theorem Valid.remainder (g : Valid w u (j+d*(n-k)) β H) :
    n ≤ 2*d*(k-j) := by
  have hd : 0 < d := by have := g.data.dim; omega
  have hb : n-k ≤ d*(n-k) := Nat.le_mul_of_pos_left _ hd
  have hc := (Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_left (j+d*(n-k)) hd)).trans
    g.moment.cube
  have he : n ≤ 2*(k-j) := by omega
  rw [mul_assoc]
  exact he.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hd))

theorem Valid.discount (g : Valid w u (j+d*(n-k)) β H) :
    level w (lift u) ^ (k-j) * exp (amount n 0 H β (loss w u)) ≤
      damp d n (loss w u) := by
  have ht := loss_nonneg g.data
  have hd := g.data.dim
  have hl : 0 ≤ level w (lift u) := norm_nonneg _
  refine (mul_le_mul_of_nonneg_right (Budget.power_bound hl _) (exp_pos _).le).trans ?_
  rw [damp,← exp_add,exp_le_exp]
  have hh := Budget.allowance_rate hd g.moment.pos ht g.ready n 0
  rw [Nat.cast_zero,add_zero] at hh
  rw [show level w (lift u) - 1 = -loss w u by unfold loss; ring]
  exact (add_le_add_right hh _).trans (Budget.residual_power hd ht g.remainder)

end Charges

end

end ArrayPermanents
