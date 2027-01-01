module

public import SpectralFactors.Entropy.Charge

@[expose] public section

/-! Total cost over edges, including negative signs and missing edges. -/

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

def edgeCost (e : Finset V) := ∑ x ∈ e, f.vertexCost x

lemma edge_nonneg (e : Finset V) : 0 ≤ f.edgeCost e :=
  sum_nonneg fun x _ => f.vertex_nonneg x

lemma edge_pair (hxy : x ≠ y) : f.edgeCost (link x y) = f.vertexCost x + f.vertexCost y := by
  simp [edgeCost,link,hxy]

lemma incidence_total (hn : Near G (Scale.unit R)) :
    ∑ e ∈ f.H, f.edgeCost e ≤ 12*tax G R d := by
  have he := inc_sum f.H univ (fun x _ => f.vertexCost x)
  simp only [inter_univ,sum_const,nsmul_eq_mul] at he
  unfold edgeCost
  rw [← he]
  apply le_trans _ (f.vertex_total hn)
  rw [mul_sum]
  exact sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_right (real_card (f.base.upper f.subH x)) (f.vertex_nonneg x))

lemma edges_tax (z : Large R d) (hs : H ⊆ G) :
    (H.card:ℝ)*Scale.unit R ≤ tax G R d := by
  rw [mul_comm,tax]
  exact mul_le_mul (scale_le z) (real_card (card_le_card hs)) (by positivity) (cost_pos z).le

lemma log_gap (hn : Near G (Scale.unit R)) :
    G.card*log (Scale.rows R) - f.H.card*log (Scale.rows R) ≤ tax G R d := by
  have h₁ := f.base.inner_near hn
  have h₂ : ((Core.inner G f.A).card:ℝ) + f.H.card = G.card := by
    exact_mod_cast card_partition G f.A
  have hl := rows_log f.scale
  have hh := mul_le_mul h₁ hl.2 hl.1 (mul_nonneg f.scale.unit_pos.le (Nat.cast_nonneg _))
  rw [← sub_mul,show (G.card:ℝ)-f.H.card = (Core.inner G f.A).card by linarith only [h₂]]
  unfold tax costScale
  linarith only [hh]

lemma loss_negative (L : Finset V → I)
    (hh : ((negatives f.H B L).card:ℝ) ≤ 2*Scale.unit R*f.H.card) :
    (∑ e ∈ f.H, if black e (B (L e)) then log (Budget.base d) else 0) ≤ 2*tax G R d := by
  have hu := real_card (card_le_card f.subH)
  have he := hh.trans (mul_le_mul_of_nonneg_left hu
    (mul_nonneg (by norm_num) f.scale.unit_pos.le))
  have hl := mul_le_mul_of_nonneg_right he (zero_le_one.trans (log_one_le f.scale))
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  unfold negatives at hl
  unfold tax costScale
  linarith only [hl]

end Zero.Frame

end

end SpectralFactors
