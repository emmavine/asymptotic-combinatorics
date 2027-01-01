module

public import ArrayPermanents.Charges.Reading

@[expose] public section

/-! The loss factor, row measures and the gain for every active row. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged Profiles
open NearTransversals (SmallScale)
open SteinerMatchings.Budget (ratio amount damp)

namespace Charges

variable {d n k j l N : ℕ} {w : Weights d n} {u : Bundle d n} {β H : ℝ}

def cost (d : ℕ) : ℝ := 256^d * 2^d

theorem cost_pos (d : ℕ) : 0 < cost d := by unfold cost; positivity

variable {I : Type} [Fintype I] [DecidableEq I]

theorem Valid.letters (g : Valid w u (j+d*(n-k)) β H)
    (hi : Fintype.card I = j+d*(n-k))
    (S : I → Finset (Fin d)) (v : I → Cell d n) (l : ℕ) :
    level w (lift u) ^ (k-j) * ‖pair (whole S u v) (cut l u)‖ ≤
      cost d ^ (j+d*(n-k)) * damp d n (loss w u) *
        Exposure.weight β (light w u β H) S (liftWords v) := by
  have g' : Valid w u (Fintype.card I) β H := by rw [hi]; exact g
  have hh := g'.raw S v l
  have hs := g'.weights S v
  rw [hi] at hh hs
  have hz : 0 ≤ level w (lift u) ^ (k-j) := pow_nonneg (norm_nonneg _) _
  have hx : 0 ≤ Exposure.weight β (light w u β H) S (liftWords v) :=
    prod_nonneg fun x _ => g.funds.toCharge.weight x
  have hu := mul_le_mul_of_nonneg_right g.discount hx
  have ht := mul_le_mul_of_nonneg_left hu (pow_nonneg (cost_pos d).le (j+d*(n-k)))
  refine (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left hs (by positivity))) hz).trans ?_
  rw [cost,mul_pow,← pow_mul,← pow_mul] at ht ⊢
  convert ht using 1 <;> ring

def mass (w : Weights d n) (u : Bundle d n) (p : ℕ) (c : Choice d j)
    (r : Index d j p) (x : Cell d n) : ℝ := ‖entries w u p c r x‖

theorem Valid.small (g : Valid w u N β H) :
    (H^6)^2 * (2*(1-level w (lift u))) ≤ 1 := by
  have he := g.ready.pair
  refine le_trans ?_ he
  have hh : H^6 ≤ (2:ℝ)^d * H^6 :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2)
    (mul_nonneg (by norm_num) (loss_nonneg g.data))

theorem Valid.row (g : Valid w u N β H) (p : ℕ) (c : Choice d j) (r : Index d j p) :
    Row w H (masks p c r) (mass w u p c r) := by
  cases r with
  | inl r => exact Layers.row g.data.law g.data.frame g.data.dim g.small (c r).val
  | inr x =>
    refine ⟨fun _ => norm_nonneg _,?_,?_⟩
    · intro y
      simp only [mass,entries,Sum.elim_inr,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (g.data.law.prob_nonneg _)]
      exact le_mul_of_one_le_left (g.data.law.prob_nonneg _)
        (one_le_pow₀ (by norm_num))
    · simp [masks]

theorem Valid.allow (g : Valid w u N β H) (p : ℕ) (c : Choice d j) (r : Index d j p) :
    Exposure.Allow β H (bonuses d j p H r) (masks p c r).card := by
  cases r with
  | inl r =>
    apply Budget.allowance g.data.dim g.moment.pos g.ready g.ready.one le_rfl
    intro he
    change (c r).val.card = 1 at he
    have := (c r).property
    omega
  | inr x =>
    exact Budget.allowance g.data.dim g.moment.pos g.ready le_rfl g.ready.one (fun _ => rfl)

theorem Valid.average {p : ℕ} (g : Valid w u (j+d*p) β H) (c : Choice d j) :
    H^j * (∑ v, (∏ r, mass w u p c r (v r)) *
      Exposure.weight β (light w u β H) (masks p c) (liftWords v)) ≤
      Tagged.price d ^ (j+d*p) * β^(2*j+d*p) := by
  have he : Exposure.Funds d (d*n) (Fintype.card (Index d j p)) β H (light w u β H) :=
    by rw [size]; exact g.funds
  have ht := Tagged.mixed (g.row p c) g.data.law he (Profiles.nonempty p c) (g.allow p c)
  rw [bonus_prod,size,widths] at ht
  exact ht

end Charges

end

end ArrayPermanents
