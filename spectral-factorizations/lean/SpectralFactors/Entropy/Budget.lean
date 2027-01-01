module

public import SpectralFactors.Resolution.Existence

@[expose] public section

/-! Accounting for normalization and one extra label in the entropy estimate. -/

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

def costScale (R d : ℕ) := Scale.unit R*log (Budget.base d)
def tax (G : Edges V) (R d : ℕ) := costScale R d * G.card

lemma four_le (z : Large R d) : 4*(R:ℝ) ≤ d := by
  simpa only [pow_one] using z.fit (c:=4) (i:=1) (by norm_num) (by decide)

lemma base_large (z : Large R d) : (R:ℝ) ≤ Budget.base d :=
  (show (R:ℝ) ≤ d by simpa only [pow_one] using z.degree (i:=1) (by decide)).trans
    (le_base d)

lemma log_one_le (z : Large R d) : 1 ≤ log (Budget.base d) := by
  rw [← exp_le_exp,exp_log (base_pos d)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 1000000)).trans
    (z.big.trans (base_large z))

lemma scale_le (z : Large R d) : Scale.unit R ≤ costScale R d :=
  le_mul_of_one_le_right z.unit_pos.le (log_one_le z)

lemma cost_pos (z : Large R d) : 0 < costScale R d :=
  z.unit_pos.trans_le (scale_le z)

lemma rows_log (z : Large R d) :
    0 ≤ log (Scale.rows R) ∧ log (Scale.rows R) ≤ log (Budget.base d) := by
  have hh : (1:ℝ) ≤ Scale.rows R := by exact_mod_cast z.rows_pos
  exact ⟨log_nonneg hh,log_le_log (zero_lt_one.trans_le hh)
    ((real_card z.rows_le).trans (le_base d))⟩

lemma one_row (z : Large R d) : log ((Scale.rows R:ℝ)+1) - log (Scale.rows R) ≤
    costScale R d := by
  have hp : (0:ℝ) < Scale.rows R := by exact_mod_cast z.rows_pos
  have hh : (R:ℝ) ≤ Scale.rows R := by
    rw [rows_cast]
    exact le_self_pow₀ z.one (by decide)
  rw [← log_div (by positivity) hp.ne',add_div,div_self hp.ne']
  have hx := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 1+1/(Scale.rows R:ℝ) by positivity)
  have he : 1/(Scale.rows R:ℝ) ≤ Scale.unit R := one_div_le_one_div_of_le z.pos hh
  linarith only [hx,he,scale_le z]

lemma loss_base (z : Large R d) : 1 / Budget.base d ≤ costScale R d :=
  (one_div_le_one_div_of_le z.pos (base_large z)).trans (scale_le z)

lemma rate_le_scale (z : Large R d) : Budget.rate d ≤ costScale R d := by
  apply le_trans _ (loss_base z)
  exact one_div_le_one_div_of_le (base_pos d) (le_self_pow₀ (base_one d) (by decide))

lemma log_plus (z : Large R d) : log (1+Scale.unit R) ≤ Scale.unit R := by
  have hu := z.unit_pos
  linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+Scale.unit R by positivity)]

end Zero.Frame

end

end SpectralFactors
