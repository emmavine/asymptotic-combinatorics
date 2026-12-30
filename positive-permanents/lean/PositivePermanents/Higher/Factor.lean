module

public import PositivePermanents.Envelope.Sharp
public import ArrayPermanents.Tails.Summation

@[expose] public section

/-! A free bound for the unexposed powers. Adapted from ArrayPermanents.Charges.Mixed, Choices and Sum. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Bundles ArrayPermanents.Multi ArrayPermanents.Layers
open ArrayPermanents.Tagged ArrayPermanents.Profiles ArrayPermanents.Charges
open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real
open SteinerMatchings.Budget (amount damp)

namespace Higher

variable {d n k j l N : ℕ} {w : Weights d n} {u : Bundle d n} {β H Z a t α : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

theorem factor_letters (g : Valid w u (j+d*(n-k)) β H)
    (_hz' : 0 ≤ Z) (hZ : level w (lift u) ^ (k-j) * exp (amount n 0 H β (loss w u)) ≤ Z)
    (hi : Fintype.card I = j+d*(n-k))
    (S : I → Finset (Fin d)) (v : I → Cell d n) (l : ℕ) :
    level w (lift u) ^ (k-j) * ‖pair (whole S u v) (cut l u)‖ ≤
      cost d ^ (j+d*(n-k)) * Z *
        Exposure.weight β (light w u β H) S (liftWords v) := by
  have g' : Valid w u (Fintype.card I) β H := by rw [hi]; exact g
  have hh := g'.raw S v l
  have hs := g'.weights S v
  rw [hi] at hh hs
  have hz : 0 ≤ level w (lift u) ^ (k-j) := pow_nonneg (norm_nonneg _) _
  have hx : 0 ≤ Exposure.weight β (light w u β H) S (liftWords v) :=
    prod_nonneg fun x _ => g.funds.toCharge.weight x
  have hu := mul_le_mul_of_nonneg_right hZ hx
  have ht := mul_le_mul_of_nonneg_left hu (pow_nonneg (cost_pos d).le (j+d*(n-k)))
  refine (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left hs (by positivity))) hz).trans ?_
  rw [cost,mul_pow,← pow_mul,← pow_mul] at ht ⊢
  convert ht using 1 <;> ring

theorem factor_fold (g : Valid w u (j+d*(n-k)) β H)
    (hz' : 0 ≤ Z) (hZ : level w (lift u) ^ (k-j) * exp (amount n 0 H β (loss w u)) ≤ Z) (c : Choice d j) (l : ℕ) :
    level w (lift u) ^ (k-j) * ‖pair (contribution w u k c) (cut l u)‖ ≤
    (cost d ^ (j+d*(n-k)) * Z) *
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
    (factor_letters g hz' hZ (size d j (n-k)) (masks (n-k) c) v l)
      (prod_nonneg fun _ _ => norm_nonneg _)

theorem factor_read (g : Valid w u (j+d*(n-k)) β H)
    (hz' : 0 ≤ Z) (hZ : level w (lift u) ^ (k-j) * exp (amount n 0 H β (loss w u)) ≤ Z) (c : Choice d j) (l : ℕ) :
    H^j * (level w (lift u) ^ (k-j) * ‖pair (contribution w u k c) (cut l u)‖) ≤
    (cost d ^ (j+d*(n-k)) * Z) *
      (Tagged.price d ^ (j+d*(n-k)) * β^(2*j+d*(n-k))) := by
  refine (mul_le_mul_of_nonneg_left (factor_fold g hz' hZ c l) (pow_nonneg
    (zero_le_one.trans g.ready.one) _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.average c) (mul_nonneg
    (pow_nonneg (cost_pos _).le _) hz')

theorem factor_single (g : Valid w u (j+d*(n-k)) β H)
    (hz' : 0 ≤ Z) (hZ : level w (lift u) ^ (k-j) * exp (amount n 0 H β (loss w u)) ≤ Z)
    (hk : k ≤ n) (c : Choice d j) (l : ℕ) :
    H^j * ‖item w u k l c‖ ≤
      rowCost d ^ (j+d*(n-k)) * β^(d*(n-k)) * Z := by
  have hh := Budget.binomial (j := j) (p := d*(n-k)) (R := 0)
    hk g.data.dim g.moment.pos g.moment.square
  rw [Nat.add_zero] at hh
  have hb := g.moment.pos
  have hl : 0 ≤ level w (lift u) := norm_nonneg _
  have hm := cost_pos d
  have hc := Tagged.price_pos d
  have ht := hz'
  have he := mul_le_mul_of_nonneg_left (factor_read g hz' hZ c l)
    (Nat.cast_nonneg (α := ℝ) (k.choose j))
  rw [item,norm_mul,prefactor,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hl,mul_assoc ((k.choose j:ℕ):ℝ),mul_left_comm]
  refine he.trans ?_
  rw [rowCost,mul_pow (cost _ * Tagged.price _) (_ * exp 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)) ht)
  rw [mul_pow (cost _) _,pow_add β]
  exact le_of_eq (by ring)

theorem factor_sum (g : Valid w u (j+d*(n-k)) β H)
    (hz' : 0 ≤ Z) (hZ : level w (lift u) ^ (k-j) * exp (amount n 0 H β (loss w u)) ≤ Z) (hk : k ≤ n) (l : ℕ) :
    H^j * ‖orderTerm w u k l j‖ ≤
      orderCost d ^ (j+d*(n-k)) * β^(d*(n-k)) * Z := by
  rw [order_sum]
  have hb := g.moment.pos
  have hh := hz'
  have hc := rowCost_pos g.data.dim
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg
    (zero_le_one.trans g.ready.one) _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (s := univ) (fun c _ => factor_single g hz' hZ hk c l)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hh
  simp only [Profiles.Choice,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have he : (Fintype.card (Mask d):ℝ)^j ≤
      ((Fintype.card (Mask d):ℝ)+1)^(j+d*(n-k)) :=
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) j).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (Nat.le_add_right _ _))
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _

end Higher

end

end PositivePermanents
