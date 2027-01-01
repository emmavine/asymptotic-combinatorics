module

public import SpectralFactors.Inventory.Guards

@[expose] public section

/-! Quantitative margins for the direct transfer inside one side. -/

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

def nearsize (R n q : ℕ) :=
  |(q:ℝ) - n/(Scale.rows R:ℝ)| ≤ tiny R 100 * (n/(Scale.rows R:ℝ))

structure Quotas (R n : ℕ) (q : I → ℕ) : Prop where
  total : ∑ i, q i = n
  close : ∀ i, nearsize R n (q i)

def volume (R n : ℕ) := tiny R 82 * (n/(Scale.rows R:ℝ))
def capacity (R d : ℕ) := tiny R 60 * per R d

lemma volume_pos (z : Large R d) (n : ℕ) : 0 ≤ volume R n :=
  mul_nonneg (z.tiny_pos _).le (by positivity)

lemma price_inner (z : Large R d) {n : ℕ} (hn : small R ≤ n) :
    volume R n + 8*volume R n/capacity R d*(weight R*per R d) <
      tiny R 8*(n/(Scale.rows R:ℝ)) := by
  let N := n/(Scale.rows R:ℝ)
  have hl : (0:ℝ) < Scale.rows R := by exact_mod_cast z.rows_pos
  have hp := z.per_pos
  have hr := z.pos
  have hh : 0 < N := div_pos (z.small_pos.trans_le hn) hl
  have he : tiny R 82*N/capacity R d*(weight R*per R d) = tiny R 18*N := by
    unfold capacity weight tiny
    field_simp
  have h₁ := price z (by decide : 8 < 82) (by decide : 8 < 18) hh he.le
  exact h₁.trans_le (half_le_self (mul_pos (z.tiny_pos _) hh).le)

lemma quota_total (hq : Quotas R H.card q) :
    (∑ i, (q i:ℤ)) = (H.card:ℤ) := by exact_mod_cast hq.total

lemma quota_request (h : f.MatrixOK B) (hs : f.Side H) (hn : small R ≤ H.card)
    (hc : f.InitialStock H B C) (hq : Quotas R H.card q) (i : I) :
    3*|((q i:ℤ):ℝ) - (C i).card| ≤ volume R H.card := by
  have hh := f.initial_size h hs hn hc i
  rw [abs_sub_comm] at hh
  have he := merge (hq.close i : |(q i:ℝ) - H.card/(Scale.rows R:ℝ)| ≤ _) hh
  have ht := mul_le_mul_of_nonneg_right
    (f.scale.absorb (c:=12) (i:=82) (j:=100) (by norm_num) (by decide))
    (show 0 ≤ H.card/(Scale.rows R:ℝ) by positivity)
  rw [Int.cast_natCast,volume]
  linarith only [he,ht]

lemma stock_supply (h : f.MatrixOK B) (hs : f.Side H) (hn : small R ≤ H.card)
    (hc : f.InitialStock H B C) :
    Supply H C (eligibleF H B) (volume R H.card) (capacity R d) (weight R*per R d) :=
  ⟨f.simpleF.sub (f.side_sub hs),hc.valid,hc.upper f h hs hn,
    volume_pos f.scale _,row_fit f.scale (by decide),
    (mul_pos f.scale.weight_pos f.scale.per_pos).le⟩

end Zero.Frame

end

end SpectralFactors
