module

public import SpectralFactors.Crossing.Negative

@[expose] public section

/-! Success probability for all constraints on the crossing assignment. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse Dealer 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable {C Q : I → Edges V} {q : I → ℕ}
variable [Nonempty V]
variable (hB : f.MatrixOK B) (qH : Deck f.H (f.eligibleH B) (f.weightsH B) R d)

/-- All constraints on an outcome of the crossing-edge experiment. -/
structure Ready (ω : qH.table.law.Outcome) : Prop where
  degree : ∀ i, Sharp (qH.table.part ω i) (f.weightsH B i) f.H R d
  different : ∀ i, Degree (qH.table.part ω i) (f.weightsH B i) f.D R d
  equal : ∀ i, Degree (qH.table.part ω i) (f.weightsH B i) f.J R d
  broad : f.Broad B (qH.table.part ω)
  robust : f.Robust B (qH.table.part ω)
  minus : ((negatives f.H B (qH.table.label ω)).card:ℝ) ≤ 2*Scale.unit R*f.H.card

def budget (d : ℕ) : ℝ := d+(d:ℝ)+d+d*(d*(4:ℝ))+d*4+1

lemma budget_le (z : Large R d) : budget d ≤ Budget.base d ^ 30 := by
  apply pay_all z
  have hd : (1:ℝ) ≤ d := by exact_mod_cast z.large
  have h₁ : (1:ℝ) ≤ (d:ℝ)^3 := one_le_pow₀ hd
  have h₂ : (d:ℝ) ≤ (d:ℝ)^3 := le_self_pow₀ hd (by decide)
  have h₃ : (d:ℝ)^2 ≤ (d:ℝ)^3 := pow_le_pow_right₀ hd (by decide)
  unfold budget
  linarith only [h₁,h₂,h₃]

include hB

theorem ready : Guard qH.table.law d (budget d) (f.Ready qH) := by
  have hi := hB.le f
  have hg := ((((qH.full_degrees hi).both (qH.sub_degrees hi f.subD)).both
    (qH.sub_degrees hi f.subJ)).both (f.broad hB qH)).both (f.robust hB qH)
  apply (hg.both (f.few_negative hB qH)).imp
  rintro ω ⟨⟨⟨⟨⟨hh,hd⟩,hj⟩,hb⟩,hr⟩,hn⟩
  exact ⟨hh,hd,hj,hb,hr,hn⟩

theorem ready_prob :
    exp (-(2 * Budget.rate d * f.H.card)) ≤ qH.table.law.prob (f.Ready qH) := by
  have hh := (f.ready hB qH).prob (budget_le f.scale)
  rwa [qH.table.card] at hh

theorem ready_witness : ∃ ω, 0 < qH.table.law.weight ω ∧ f.Ready qH ω :=
  (f.ready hB qH).exists_pos (budget_le f.scale)

end Zero.Frame

end

end SpectralFactors
