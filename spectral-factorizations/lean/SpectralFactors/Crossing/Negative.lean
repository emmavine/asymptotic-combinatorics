module

public import SpectralFactors.Crossing.Expansion

@[expose] public section

/-! Limiting the number of edges assigned with two negative symbols. -/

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

def negatives (G : Edges V) (B : I → V → Bool) (L : Finset V → I) :=
  G.filter fun e => black e (B (L e))

def blackSample := qH.table.sample (fun e i => black e (B i))

lemma black_sel (ω : qH.table.law.Outcome) :
    (f.blackSample qH).sel f.H ω = negatives f.H B (qH.table.label ω) := by
  ext e
  rw [Sample.mem_sel,negatives,mem_filter]
  rfl

lemma weight_neg (he : e ∈ f.H) :
    (f.blackSample qH).density e =
      (∑ i, f.valNeg (B i) e) / Dealer.total (f.weightsH B) e := by
  rw [blackSample,qH.table.marginal _ he,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [qH.prob,f.black_eq he]
  by_cases hh : black e (B i) <;> simp [hh,weightsH]

include hB

lemma black_prob (he : e ∈ f.H) : (f.blackSample qH).density e ≤ Scale.unit R := by
  rw [f.weight_neg qH he,div_le_iff₀ (qH.pos he)]
  have he' := (abs_le.mp (qH.normal e he)).1
  change -(precision R*Scale.rows R) ≤
    Dealer.total (f.weightsH B) e - Scale.rows R at he'
  have hu : precision R ≤ 1/4 :=
    (prec_low f.scale).trans (f.scale.unit_le.trans (by norm_num))
  have hl : (Scale.rows R:ℝ)*(3/4) ≤ Dealer.total (f.weightsH B) e := by
    linarith only [he',mul_le_mul_of_nonneg_right hu (qH.rows_pos.le)]
  apply (hB.normal.minus e he).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl f.scale.unit_pos.le

lemma black_mass :
    (f.blackSample qH).mass f.H ≤ Scale.unit R*f.H.card := by
  apply (sum_le_sum (s:=f.H) (fun _ he => f.black_prob hB qH he)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

lemma few_negative : Guard qH.table.law d 1 (fun ω =>
    ((negatives f.H B (qH.table.label ω)).card:ℝ) ≤ 2*Scale.unit R*f.H.card) := by
  have he (i) : ((f.blackSample qH).bag f.H i).card ≤ 2 :=
    (qH.table.sparse _ (Subset.refl _) i).trans (by decide)
  apply (Bonds.total f.scale.large he (positive f.scale f.manyH)
    (total_bound f.scale f.manyH (Nat.cast_nonneg _) le_rfl)).imp
  intro ω h
  rw [f.black_sel] at h
  have hn := mul_le_mul_of_nonneg_right
    ((small_noise f.scale).trans (error_unit f.scale))
    (Nat.cast_nonneg f.H.card : (0:ℝ) ≤ _)
  linarith only [(abs_le.mp h).2,f.black_mass hB qH,hn]

end Zero.Frame

end

end SpectralFactors
