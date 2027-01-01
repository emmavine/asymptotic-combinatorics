module

public import SpectralFactors.Dealer.Stocks

@[expose] public section

/-! The label distribution and overlap supplies for one internal side. -/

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

def eligibleF (H : Edges V) (B : I → V → Bool) (i : I) := apart H (B i)
def weightsF (B : I → V → Bool) (i : I) := f.valF (B i)

lemma apart_inside (hs : H ⊆ G) (he : e ∈ H) (a : V → Bool) :
    e ∈ apart H a ↔ e ∈ apart G a := by
  simp only [apart,mem_cut,he,hs he,true_and]

lemma MatrixOK.local_eligible (h : f.MatrixOK B) (hs : H ⊆ f.F) (he : e ∈ H) :
    ∃ i, e ∈ eligibleF H B i := by
  have hh := (abs_le.mp (h.normal.inner e (hs he))).1
  by_contra! hne
  have hz : (∑ i, f.valF (B i) e) = 0 := by
    refine sum_eq_zero fun i _ => (f.valF_eligible (hs he) (B i)).2 ?_
    exact (apart_inside hs he (B i)).not.mp (hne i)
  have hp : (0:ℝ) < Scale.rows R := by exact_mod_cast f.scale.rows_pos
  rw [hz] at hh
  linarith only [hh,hp,mul_le_mul_of_nonneg_right (prec_small f.scale) hp.le]

lemma MatrixOK.deck (h : f.MatrixOK B) (hs : f.Side H) (hn : Scale.small R ≤ H.card) :
    Deck H (eligibleF H B) (f.weightsF B) R d := by
  have ht := f.side_sub hs
  have hu := ht.trans f.inF
  refine ⟨f.scale,f.simple.sub hu,f.base.upper hu,card_pos.mp
    (by exact_mod_cast f.scale.small_pos.trans_le hn),fun e he =>
    h.normal.inner e (ht he),?_⟩
  intro e he i
  rw [eligibleF,apart_inside ht he]
  exact f.valF_eligible (ht he) (B i)

def Wide (H : Edges V) (B : I → V → Bool) (C : I → Edges V) (R : ℕ) :=
  ∀ i j, i ≠ j → tiny R 8*(H.card/(Scale.rows R:ℝ)) ≤ (C i ∩ eligibleF H B j).card

structure InitialStock (H : Edges V) (B : I → V → Bool) (C : I → Edges V) : Prop where
  valid : Valid H (eligibleF H B) C
  degree : ∀ i, Sharp (C i) (f.weightsF B i) H R d
  sizes : ∀ i, Estimate (C i) (f.weightsF B i) H R H.card
  wide : Wide H B C R

lemma MatrixOK.overlap (h : f.MatrixOK B) (hs : f.Side H) (hn : Scale.small R ≤ H.card)
    (hij : i ≠ j) :
    tiny R 6*H.card ≤ (eligibleF H B i ∩ eligibleF H B j).card := by
  apply (mul_le_mul_of_nonneg_right (f.scale.decrease (by decide : 5 ≤ 6))
    (Nat.cast_nonneg H.card : (0:ℝ) ≤ _)).trans
  exact (h.pairs i j hij).onSide f hs hn

end Zero.Frame

end

end SpectralFactors
