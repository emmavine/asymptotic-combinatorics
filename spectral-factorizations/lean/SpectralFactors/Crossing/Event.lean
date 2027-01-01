module

public import SpectralFactors.Crossing.Budget
public import SpectralFactors.Apportion.Cases

@[expose] public section

/-! Residual degree condition for the prescribed flow after the internal transfer. -/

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

lemma scaled_target (hg : f.Good b) (x : V) :
    |(f.r:ℝ) - f.load b x / Scale.rows R| ≤ tiny R 100*per R d := by
  have hh := hg.accurate x
  have hl : (0:ℝ) < Scale.rows R := by exact_mod_cast f.scale.rows_pos
  rw [f.plan.degree,per,← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hl,
    abs_sub_comm]
  exact div_le_div_of_nonneg_right hh hl.le

lemma local_error {α β γ theta : ℝ} (ha : |α| ≤ tiny R 100*per R d)
    (hb : |β| ≤ 2*capacity R d) (hc : |γ| ≤ 2*tiny R 100*per R d)
    (hd : |theta| ≤ 2*tiny R 100*per R d) :
    |α - β - γ - f.z*theta| ≤ 4*tiny R 60 * per R d := by
  have hl : |f.z*theta| ≤ 2*tiny R 100*per R d := by
    rw [abs_mul,abs_of_nonneg f.z_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) f.z_one).trans hd
  have ht := mul_le_mul_of_nonneg_right
    (f.scale.absorb (c:=5) (i:=60) (j:=100) (by norm_num) (by decide)) f.scale.per_pos.le
  unfold capacity at hb
  rw [abs_le] at ha hb hc hl ⊢
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hl.1,hl.2,ht,
    mul_pos (f.scale.tiny_pos 60) f.scale.per_pos]

lemma approx (hB : f.MatrixOK B) (hC : f.Assigned B C) {ω : qH.table.law.Outcome}
    (hω : f.Ready qH ω) (i : I) (x : V) :
    |(f.r:ℝ) - deg (C i) x - deg (f.D ∩ qH.table.part ω i) x -
      (1-2*f.c)*deg (f.J ∩ qH.table.part ω i) x| ≤ 4*tiny R 60*per R d := by
  have hd : |(deg (f.D ∩ qH.table.part ω i) x:ℝ) -
      f.loadH f.D (B i) x / Scale.rows R| ≤ 2*tiny R 100*per R d :=
    hω.different i x
  have hj : |(deg (f.J ∩ qH.table.part ω i) x:ℝ) -
      f.loadH f.J (B i) x / Scale.rows R| ≤ 2*tiny R 100*per R d :=
    hω.equal i x
  have hh := f.local_error (f.scaled_target (hB.good i) x) (hC.degree i x) hd hj
  rw [load,z] at hh
  convert hh using 2
  ring

end Zero.Frame

end

end SpectralFactors
