module

public import SpectralFactors.Crossing.Setup

@[expose] public section

/-! Positive supplies on the designated orientation of bridges. -/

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

include hB

lemma bridge_stock (hij : i ≠ j) (v w : Bool) :
    Guard qH.table.law d 1 (fun ω => tiny R 8*(Fintype.card V*per R d:ℝ) ≤
      ((f.allowed (B i) v ∩ f.allowed (B j) w) ∩ qH.table.part ω i).card) := by
  let S := f.allowed (B i) v ∩ f.allowed (B j) w
  have he : S ⊆ f.bridge := inter_subset_left.trans (f.allowed_sub _ _)
  have hc : S ⊆ f.H := he.trans (f.subBridge.trans f.subD)
  have hh : S ⊆ f.eligibleH B i := inter_subset_left.trans (f.allowed_in _ _)
  have hu : (S.card:ℝ) ≤ (Fintype.card V:ℝ)*d :=
    (real_card (card_le_card he)).trans (Core.bridge_upper f.base _)
  have ht := (hB.pairs i j hij).bridges v w
  rw [per,← mul_div_assoc]
  exact qH.stock hc hh f.nd hu ht

lemma broad :
    Guard qH.table.law d (d*(d*(4:ℝ))) (fun ω => f.Broad B (qH.table.part ω)) := by
  let g (i j : I) (v w : Bool) (ω : qH.table.law.Outcome) :=
    tiny R 8*(Fintype.card V*per R d:ℝ) ≤
      ((f.allowed (B i) v ∩ f.allowed (B j) w) ∩ qH.table.part ω i).card
  exact distinct (hB.le f) (fun i j ω => ∀ v w, g i j v w ω) (by norm_num)
    (fun i j hij => signs (g i j) (f.bridge_stock hB qH hij))

end Zero.Frame

end

end SpectralFactors
