module

public import SpectralFactors.Inventory.Prices

@[expose] public section

/-! Exact quotas on a large side, automatic degree control on a small side. -/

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

def local_sum (H : Edges V) (b : V → Bool) (x : V) :=
  ∑ e ∈ starAt H x, f.valF b e

/-- Per-side control after the exact adjustment. -/
structure Stock (H : Edges V) (B : I → V → Bool) (Q : I → Edges V) : Prop where
  valid : Valid H (eligibleF H B) Q
  approx : ∀ i x,
    |(deg (Q i) x:ℝ) - f.local_sum H (B i) x / Scale.rows R| ≤ 2*capacity R d

lemma transferred (hc : f.InitialStock H B C) (hv : Valid H (eligibleF H B) Q)
    (ht : Close C Q (volume R H.card) (capacity R d)) : f.Stock H B Q := by
  refine ⟨hv,?_⟩
  intro i x
  have hh := merge (degree_diff ht i x) (hc.degree i x)
  apply hh.trans
  have hu := mul_le_mul_of_nonneg_right
    (f.scale.absorb (c:=2) (i:=60) (j:=100) (by norm_num) (by decide)) f.scale.per_pos.le
  unfold capacity
  linarith only [hu]

theorem large_side (h : f.MatrixOK B) (hs : f.Side H) (hn : small R ≤ H.card)
    (hq : Quotas R H.card q) :
    ∃ Q, f.Stock H B Q ∧ ∀ i, (Q i).card = q i := by
  obtain ⟨C,hc⟩ := f.initial_stock h hs hn
  have hs' := f.stock_supply h hs hn hc
  have hr (i j : I) (hne : i ≠ j) : Rich C (eligibleF H B)
      (volume R H.card) (capacity R d) (weight R*per R d) i j :=
    ⟨hne,(price_inner f.scale hn).trans_le (hc.wide i j hne)⟩
  obtain ⟨Q,hv,ht,hu⟩ :=
    direct_quota hs' hr (quota_total hq) (f.quota_request h hs hn hc hq)
  exact ⟨Q,f.transferred hc hv hu,fun i => by exact_mod_cast ht i⟩

lemma local_range (hs : H ⊆ f.F) (b : V → Bool) (x : V) :
    0 ≤ f.local_sum H b x ∧ f.local_sum H b x ≤ (H.card:ℝ)*weight R := by
  have hh (e) (he : e ∈ starAt H x) : 0 ≤ f.valF b e ∧ f.valF b e ≤ weight R :=
    (f.wF_bound _).eval f.simpleF (hs (star_sub H x he)) _
  refine ⟨sum_nonneg fun e he => (hh e he).1,?_⟩
  apply (sum_le_sum (s:=starAt H x) (fun e he => (hh e he).2)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (real_card (deg_le_card H x)) f.scale.weight_pos.le

lemma weight_rows (z : Large R d) : weight R ≤ (Scale.rows R:ℝ) := by
  rw [rows_cast]
  exact z.monotone (by decide)

lemma small_side (hs : f.Side H) (hn : (H.card:ℝ) < small R)
    (hv : Valid H (eligibleF H B) Q) : f.Stock H B Q := by
  have z := f.scale
  have ht := hn.le.trans (z.small_per.trans
    (mul_le_mul_of_nonneg_right (z.decrease (by decide : 60 ≤ 1000)) z.per_pos.le))
  change (H.card:ℝ) ≤ capacity R d at ht
  have hl : (0:ℝ) < Scale.rows R := by exact_mod_cast z.rows_pos
  refine ⟨hv,?_⟩
  intro i x
  have he := real_card ((deg_le_card (Q i) x).trans (card_le_card (hv.sub i)))
  obtain ⟨ha,hb⟩ := f.local_range (f.side_sub hs) (B i) x
  have hc : f.local_sum H (B i) x / Scale.rows R ≤ H.card :=
    (div_le_iff₀ hl).mpr (hb.trans (mul_le_mul_of_nonneg_left (weight_rows z)
      (Nat.cast_nonneg _)))
  rw [abs_le]
  constructor <;> linarith only [he,ht,hc,div_nonneg ha hl.le,
    (Nat.cast_nonneg (deg (Q i) x) : (0:ℝ) ≤ _)]

end Zero.Frame

end

end SpectralFactors
