module

public import SpectralFactors.NearCount.Balls

@[expose] public section

/-! The finite lower bound in the nearly bipartite case. -/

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

include f in
lemma exponential_lower (hn : Near G (Scale.unit R)) :
    exp ((G.card:ℝ)*(log d - 2 - 32*costScale R d)) ≤ (col G d:ℝ) := by
  let I := Fin (Scale.rows R)
  have hi : Fintype.card I = Scale.rows R := Fintype.card_fin _
  obtain ⟨B,hB⟩ := f.matrix hi
  have hp := f.partitions hB hn
  have hh := f.count_parts hi
  apply le_trans _ hh
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (exp_pos _).le)
  rw [← exp_add]
  apply exp_le_exp.mpr
  have ht := overhead (G:=G) f.scale
  unfold reference
  unfold tax at ht ⊢
  linarith only [ht]

include f in
lemma finite_rate (hn : Near G (Scale.unit R)) :
    log d - 2 - 32*costScale R d ≤ SpectralFactors.rate G d := by
  have hh := f.exponential_lower hn
  have hl := log_le_log (exp_pos _) hh
  rw [log_exp] at hl
  rw [SpectralFactors.rate,← f.base.half_edges,le_div_iff₀ f.positive_edges,mul_comm]
  exact hl

theorem finite_lower (z : Large R d) (he : Even (Fintype.card V)) (hg : Simple G)
    (hr : Regular G d) (hx : Expands G univ (Scale.unit R*d/2)) (hn : Near G (Scale.unit R)) :
    log d - 2 - 100*Scale.unit R*log (Budget.base d) ≤ SpectralFactors.rate G d := by
  obtain ⟨f⟩ := frame z he hg hr hx
  have ht := f.finite_rate hn
  have hp := cost_pos z
  unfold costScale at ht hp
  linarith only [ht,hp]

end Zero.Frame

end

end SpectralFactors
