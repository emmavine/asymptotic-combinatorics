module

public import SpectralFactors.NearCount.Centers

@[expose] public section

/-! Bounding the fibers of the covering by Hamming balls. -/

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

lemma ball_cost :
    f.H.card / Budget.base d + 2*f.radius*log (Budget.base d) ≤ 13*tax G R d := by
  have hh : f.H.card / Budget.base d ≤ tax G R d := by
    rw [div_eq_mul_inv,mul_comm,← one_div]
    exact mul_le_mul (loss_base f.scale) (real_card (card_le_card f.subH)) (by positivity)
      (cost_pos f.scale).le
  have hl := mul_le_mul_of_nonneg_right f.radius_bound (zero_le_one.trans (log_one_le f.scale))
  unfold tax costScale at hh ⊢
  linarith only [hh,hl]

lemma ball_bound (hB : f.MatrixOK B) :
    ((f.accepted qH).card:ℝ) ≤ (f.family I).card * exp (13*tax G R d) := by
  have hz : Fintype.card (Option I) ≤ d+1 := by
    rw [Fintype.card_option]
    exact Nat.add_le_add_right (hB.le f) _
  apply le_trans (Hamming.cover (m:=f.radius) (d:=d) f.H (f.accepted qH) (f.family I) (f.word qH) owner hz
    (fun _ _ _ _ => f.word_injective qH) (fun _ h => f.center qH hB h))
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr f.ball_cost) (Nat.cast_nonneg _)

lemma partitions (hB : f.MatrixOK B) (hn : Near G (Scale.unit R)) :
    exp (reference G R - 31*tax G R d) ≤ ((f.family I).card:ℝ) := by
  have q := hB.crossDeck f
  have hh := (f.many_words q hB hn).trans (f.ball_bound q hB)
  apply le_of_mul_le_mul_right _ (exp_pos (13*tax G R d))
  rw [← exp_add]
  exact le_trans (le_of_eq (congrArg exp (by ring))) hh

lemma overhead (z : Large R d) :
    (G.card:ℝ)*(log ((Scale.rows R:ℝ)+1) - log (Scale.rows R)) ≤ tax G R d := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (one_row z) (Nat.cast_nonneg _)

end Zero.Frame

end

end SpectralFactors
