module

public import SpectralFactors.Inventory.Setup

@[expose] public section

/-! Simultaneous degree, size and availability constraints. -/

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

lemma stock_guards (h : f.MatrixOK B) (hs : f.Side H) (hn : small R ≤ H.card)
    (q : Deck H (eligibleF H B) (f.weightsF B) R d) :
    Guard q.table.law d (d*(d*(1:ℝ))) (fun ω => Wide H B (q.table.part ω) R) := by
  let g (i j : I) (ω : q.table.law.Outcome) :=
    tiny R 8*(H.card/(Scale.rows R:ℝ)) ≤
      (q.table.part ω i ∩ eligibleF H B j).card
  apply distinct (h.le f) g (by norm_num)
  intro i j hij
  have hh : eligibleF H B i ∩ eligibleF H B j ⊆ H :=
    inter_subset_left.trans (apart_sub H (B i))
  exact q.inherited_stock hh inter_subset_left inter_subset_right hn
    (real_card (card_le_card hh)) (h.overlap f hs hn hij)

lemma pay_stock (z : Large R d) :
    (d:ℝ)+d+d*(d*(1:ℝ)) ≤ Budget.base d ^ 30 := by
  apply pay_all z
  have hd : (1:ℝ) ≤ d := by exact_mod_cast z.large
  have h₂ : (d:ℝ) ≤ (d:ℝ)^3 := le_self_pow₀ hd (by decide)
  have h₃ : (d:ℝ)^2 ≤ (d:ℝ)^3 := pow_le_pow_right₀ hd (by decide)
  linarith only [h₂,h₃,z.dpos]

lemma initial_stock (h : f.MatrixOK B) (hs : f.Side H) (hn : small R ≤ H.card) :
    ∃ C, f.InitialStock H B C := by
  have q := h.deck f hs hn
  have hh := ((q.full_degrees (h.le f)).both (q.sizes (h.le f) hn)).both
    (f.stock_guards h hs hn q)
  obtain ⟨ω,hω,⟨⟨hd,hc⟩,ht⟩⟩ := hh.exists_pos (pay_stock f.scale)
  exact ⟨q.table.part ω,q.valid hω,hd,hc,ht⟩

lemma InitialStock.upper (h : f.MatrixOK B) (hs : f.Side H) (hn : small R ≤ H.card)
    (hc : f.InitialStock H B C) (i : I) (x : V) :
    (deg (C i) x:ℝ) ≤ weight R * per R d :=
  (h.deck f hs hn).full_upper (hc.valid.sub i) (hc.degree i) x

lemma initial_size (h : f.MatrixOK B) (hs : f.Side H) (hn : small R ≤ H.card)
    (hc : f.InitialStock H B C) (i : I) :
    |((C i).card:ℝ) - H.card/(Scale.rows R:ℝ)| ≤
      3*tiny R 100 * (H.card/(Scale.rows R:ℝ)) := by
  have ht := (hc.sizes i).whole (hc.valid.sub i)
  have he : |(∑ e ∈ H, f.weightsF B i e) / Scale.rows R - H.card/(Scale.rows R:ℝ)| ≤
      tiny R 100 * (H.card/(Scale.rows R:ℝ)) := by
    have hu : (0:ℝ) < Scale.rows R := by exact_mod_cast f.scale.rows_pos
    rw [← sub_div,abs_div,abs_of_pos hu,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((h.good i).control f hs hn) hu.le
  exact (merge ht he).trans_eq (by ring)

end Zero.Frame

end

end SpectralFactors
