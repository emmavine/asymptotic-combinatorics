module

public import ArrayPermanents.Charges.Mixed

@[expose] public section

/-! Summation over the cell variables and cancellation of the binomial cost. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged Profiles
open NearTransversals (SmallScale)
open SteinerMatchings.Budget (ratio amount damp)

namespace Charges

variable {d n k j l N : ℕ} {w : Weights d n} {u : Bundle d n} {β H : ℝ}

theorem Valid.fold (g : Valid w u (j+d*(n-k)) β H) (c : Choice d j) (l : ℕ) :
    level w (lift u) ^ (k-j) * ‖pair (contribution w u k c) (cut l u)‖ ≤
    (cost d ^ (j+d*(n-k)) * damp d n (loss w u)) *
      ∑ v, (∏ r, mass w u (n-k) c r (v r)) *
        Exposure.weight β (light w u β H) (masks (n-k) c) (liftWords v) := by
  rw [contribution,build_cut]
  have hl : 0 ≤ level w (lift u) := norm_nonneg _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hl _)).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [norm_mul,norm_prod,mul_left_comm _ (∏ r, ‖entries w u (n-k) c r (v r)‖),
    mul_left_comm (cost d ^ _ * _) (∏ r, mass w u (n-k) c r (v r))]
  exact mul_le_mul_of_nonneg_left
    (g.letters (size d j (n-k)) (masks (n-k) c) v l)
      (prod_nonneg fun _ _ => norm_nonneg _)

theorem Valid.read (g : Valid w u (j+d*(n-k)) β H) (c : Choice d j) (l : ℕ) :
    H^j * (level w (lift u) ^ (k-j) * ‖pair (contribution w u k c) (cut l u)‖) ≤
    (cost d ^ (j+d*(n-k)) * damp d n (loss w u)) *
      (Tagged.price d ^ (j+d*(n-k)) * β^(2*j+d*(n-k))) := by
  refine (mul_le_mul_of_nonneg_left (g.fold c l) (pow_nonneg
    (zero_le_one.trans g.ready.one) _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.average c) (mul_nonneg
    (pow_nonneg (cost_pos _).le _) (Budget.damp_pos _ _ _).le)

def rowCost (d : ℕ) := cost d * Tagged.price d * ((d:ℝ) * exp 1)

theorem rowCost_pos (hd : 4 ≤ d) : 0 < rowCost d := by
  have hh : 0 < d := by omega
  have := cost_pos d
  have := Tagged.price_pos d
  unfold rowCost
  positivity

theorem Valid.single (g : Valid w u (j+d*(n-k)) β H)
    (hk : k ≤ n) (c : Choice d j) (l : ℕ) :
    H^j * ‖item w u k l c‖ ≤
      rowCost d ^ (j+d*(n-k)) * β^(d*(n-k)) * damp d n (loss w u) := by
  have hh := Budget.binomial (j := j) (p := d*(n-k)) (R := 0)
    hk g.data.dim g.moment.pos g.moment.square
  rw [Nat.add_zero] at hh
  have hb := g.moment.pos
  have hl : 0 ≤ level w (lift u) := norm_nonneg _
  have hm := cost_pos d
  have hc := Tagged.price_pos d
  have ht := Budget.damp_pos d n (loss w u)
  have he := mul_le_mul_of_nonneg_left (g.read c l)
    (Nat.cast_nonneg (α := ℝ) (k.choose j))
  rw [item,norm_mul,prefactor,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hl,mul_assoc ((k.choose j:ℕ):ℝ),mul_left_comm]
  refine he.trans ?_
  rw [rowCost,mul_pow (cost _ * Tagged.price _) (_ * exp 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)) ht.le)
  rw [mul_pow (cost _) _,pow_add β]
  exact le_of_eq (by ring)

end Charges

end

end ArrayPermanents
