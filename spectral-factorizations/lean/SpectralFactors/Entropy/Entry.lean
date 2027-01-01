module

public import SpectralFactors.Entropy.Incidence

@[expose] public section

/-! Cost of a single crossing edge of positive probability. -/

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

lemma entry_plus (he : e ∈ f.H) (hs : e ∈ same f.H b) (hb : ¬ black e b)
    (hp : 0 < f.valH b e) : log (f.valH b e) ≤ f.edgeCost e := by
  obtain ⟨x,y,hxy,rfl⟩ := f.simpleH.pair he
  have hh := log_le_log hp (f.plus_bound he hs hb)
  rw [one_div,log_inv,log_mul (f.p_pos x).ne' (f.p_pos y).ne'] at hh
  rw [f.edge_pair hxy]
  linarith only [hh,f.log_cost x,f.log_cost y]

lemma entry_cost (he : e ∈ f.H) (b : V → Bool) (hp : 0 < f.valH b e) :
    log (f.valH b e) ≤ f.edgeCost e + if black e b then log (Budget.base d) else 0 := by
  have hs : e ∈ same f.H b := by
    by_contra hn
    exact hp.ne' ((f.valH_eligible he b).2 hn)
  split
  · have hh := ((f.valH_eligible he b).1 hs).2
    have hu := f.scale.fit (c:=16) (i:=2) (by norm_num) (by decide)
    exact (log_le_log hp (hh.trans (hu.trans (le_base d)))).trans
      (le_add_of_nonneg_left (f.edge_nonneg e))
  next hb => simpa only [add_zero] using f.entry_plus he hs hb hp

lemma log_entry (he : e ∈ f.H) (i : I) (hp : 0 < qH.table.p e i) :
    log (qH.table.p e i) + log (Scale.rows R) ≤
      Scale.unit R + f.edgeCost e + if black e (B i) then log (Budget.base d) else 0 := by
  have hw : 0 < f.valH (B i) e := by
    have hs := qH.support e he i hp
    exact (div_pos f.scale.unit_pos (by norm_num)).trans_le ((f.valH_eligible he (B i)).1 hs).1
  have h₀ := f.scale.unit_pos
  have hl := log_le_log (mul_pos hp qH.rows_pos) (qH.ratio he i)
  change _ ≤ log ((1+Scale.unit R)*f.valH (B i) e) at hl
  rw [log_mul hp.ne' qH.rows_pos.ne',log_mul (by positivity) hw.ne'] at hl
  linarith only [hl,log_plus f.scale,f.entry_cost he (B i) hw]

end Zero.Frame

end

end SpectralFactors
