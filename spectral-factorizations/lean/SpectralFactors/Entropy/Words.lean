module

public import SpectralFactors.Entropy.Product

@[expose] public section

/-! Counting positive-weight successful words by their total probability. -/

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

def accepted := univ.filter (fun ω => 0 < qH.table.law.weight ω ∧ f.Ready qH ω)

lemma accepts {ω : qH.table.law.Outcome} : ω ∈ f.accepted qH ↔
    0 < qH.table.law.weight ω ∧ f.Ready qH ω := by
  simp only [accepted,mem_filter,mem_univ,true_and]

lemma accepted_mass :
    qH.table.law.prob (f.Ready qH) = ∑ ω ∈ f.accepted qH, qH.table.law.weight ω := by
  rw [qH.table.law.prob_eq,accepted,sum_filter]
  apply sum_congr rfl
  intro ω _
  by_cases hp : 0 < qH.table.law.weight ω
  · simp [hp]
  · have hh := le_antisymm (le_of_not_gt hp) (qH.table.law.weight_nonneg ω)
    simp [hh]

theorem many_words (hB : f.MatrixOK B) (hn : Near G (Scale.unit R)) :
    exp (reference G R - 18*tax G R d) ≤ ((f.accepted qH).card:ℝ) := by
  have hh := sum_le_sum (s:=f.accepted qH) fun ω hω =>
    f.word_bound qH hn (f.accepts qH |>.mp hω).1 (f.accepts qH |>.mp hω).2
  rw [← f.accepted_mass qH,sum_const,nsmul_eq_mul] at hh
  have hl := (f.ready_prob hB qH).trans hh
  apply le_of_mul_le_mul_right _ (exp_pos (multiplicity G R d))
  rw [← exp_add]
  apply le_trans _ hl
  apply exp_le_exp.mpr
  unfold multiplicity
  linarith only [price_guard f.scale f.subH]

end Zero.Frame

end

end SpectralFactors
