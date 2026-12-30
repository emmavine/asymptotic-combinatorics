module

public import ArrayPermanents.Charges.Damping

@[expose] public section

/-! Bounding each part and combining their singleton weights. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged Profiles
open NearTransversals (SmallScale)
open SteinerMatchings.Budget (ratio amount damp)

namespace Charges

variable {d n k j l N : ℕ} {w : Weights d n} {u : Bundle d n} {β H : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

open NearTransversals.Words (singles hist hist_length)

theorem Valid.component (g : Valid w u (Fintype.card I) β H)
    (S : I → Finset (Fin d)) (v : I → Cell d n) (l : ℕ) (i : Fin d) :
    ‖if (positions S i).card ≤ l then NearTransversals.reading (Profiles.component S u v i)
      else 0‖ ≤
    256^(positions S i).card * ∏ t ∈ singles (hist (positions S i) (fun r => v r i)),
      (β + dev u (tag i t)) := by
  have he : (positions S i).card ≤ d*Fintype.card I :=
    (card_le_univ _).trans (Nat.le_mul_of_pos_left _ (by have := g.data.dim; omega))
  split
  · have hh := Reading.word_bound n _ β g.moment ∅ (u i) (g.data.peak.on i)
      (fun t => sup_two g.data.frame (i,t)) (positions S i) (fun r => v r i)
      (by rw [card_empty]; omega)
    rw [← laws_read]
    simpa only [Profiles.component,dev_tag,card_empty,Nat.sub_zero,Nat.add_zero] using hh
  · rw [norm_zero]
    exact mul_nonneg (by positivity)
      (prod_nonneg fun _ _ => add_nonneg g.moment.pos.le (dev_nonneg _ _))

theorem Valid.raw (g : Valid w u (Fintype.card I) β H)
    (S : I → Finset (Fin d)) (v : I → Cell d n) (l : ℕ) :
    ‖pair (whole S u v) (cut l u)‖ ≤ 256^(d*Fintype.card I) *
      Exposure.weight β (dev u) S (liftWords v) := by
  rw [whole_cut g.data.peak.on,norm_prod,Tagged.weight_eq]
  refine (prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _)
    (fun i _ => g.component S v l i)).trans ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,sizes]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Exposure.slots_upper S))
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
      add_nonneg g.moment.pos.le (dev_nonneg _ _))

theorem Valid.weights (g : Valid w u (Fintype.card I) β H)
    (S : I → Finset (Fin d)) (v : I → Cell d n) :
    Exposure.weight β (dev u) S (liftWords v) ≤
    (2:ℝ)^(d*Fintype.card I) * exp (amount n 0 H β (loss w u)) *
      Exposure.weight β (light w u β H) S (liftWords v) := by
  apply g.stretch
  have he := NearTransversals.Reveal.singles_le
    (hist (Exposure.slots S) (Exposure.readSlot (liftWords v)))
  rw [hist_length] at he
  exact he.trans (Exposure.slots_upper S)

end Charges

end

end ArrayPermanents
