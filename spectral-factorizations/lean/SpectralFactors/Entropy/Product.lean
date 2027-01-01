module

public import SpectralFactors.Entropy.Entry

@[expose] public section

/-! An upper bound on the probability of any successful labeling. -/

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
variable (qH : Deck f.H (f.eligibleH B) (f.weightsH B) R d)

def reference (G : Edges V) (R : ℕ) := G.card*log (Scale.rows R)

def multiplicity (G : Edges V) (R d : ℕ) := 16*tax G R d - reference G R

lemma log_word {ω : qH.table.law.Outcome} (hω : 0 < qH.table.law.weight ω) :
    log (qH.table.law.weight ω) = ∑ e ∈ f.H, log (qH.table.p e (qH.table.label ω e)) := by
  rw [qH.table.weight]
  exact Real.log_prod (fun _ he => (qH.table.label_pos hω he).ne')

lemma word_bound (hn : Near G (Scale.unit R)) {ω : qH.table.law.Outcome}
    (hω : 0 < qH.table.law.weight ω) (hr : f.Ready qH ω) :
    qH.table.law.weight ω ≤ exp (multiplicity G R d) := by
  have ha := sum_le_sum (s:=f.H) fun e he =>
    f.log_entry qH he (qH.table.label ω e) (qH.table.label_pos hω he)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at ha
  have hb := f.incidence_total hn
  have hc := f.loss_negative (B:=B) (qH.table.label ω) hr.minus
  rw [← log_le_log_iff hω (exp_pos _),log_exp,f.log_word qH hω]
  unfold multiplicity reference
  linarith only [ha,hb,hc,f.log_gap hn,edges_tax f.scale f.subH]

lemma price_guard (z : Large R d) (hs : H ⊆ G) :
    2*Budget.rate d*H.card ≤ 2*tax G R d := by
  have he := mul_le_mul (rate_le_scale z) (real_card (card_le_card hs)) (by positivity)
    (cost_pos z).le
  unfold tax
  linarith only [he]

lemma asset_pos (z : Large R d) : 0 ≤ tax G R d :=
  mul_nonneg (cost_pos z).le (Nat.cast_nonneg _)

end Zero.Frame

end

end SpectralFactors
