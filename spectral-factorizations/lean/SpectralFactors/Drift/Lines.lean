module

public import SpectralFactors.Drift.Totals

@[expose] public section

/-! Normalization on all edges and the cost of the negative sign. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}

/-- Normalization of each edge over all ordinary rows. -/
def Normal (H : Edges V) (w : I → Finset V → ℝ) (R : ℕ) :=
  ∀ e ∈ H, |(∑ i, w i e) - Scale.rows R| ≤ precision R*Scale.rows R

def Minus (B : I → V → Bool) :=
  ∀ e ∈ f.H, (∑ i, f.valNeg (B i) e) ≤ Scale.unit R*Scale.rows R*(3/4)

structure Normalized (B : I → V → Bool) : Prop where
  inner : Normal f.F (fun i => f.valF (B i)) R
  cross : Normal f.H (fun i => f.valH (B i)) R
  minus : f.Minus B

variable (T : Rows.Survey P I f.A (tile R) f.k f.p (slack R))

lemma normalized (hi : Fintype.card I = Scale.rows R) :
    Guard P d 3 (fun ω => f.Normalized (f.realized T ω)) := by
  have hd := f.base.upper f.subH
  have hiF := Prepared.normalized f.scale T f.margin hi f.simpleF
    (f.base.upper f.inF) (f.wF_bound _)
  have hiH := Prepared.normalized f.scale T f.margin hi f.simpleH hd (f.wH_bound _)
  have hiN := Prepared.normalized f.scale T f.margin hi f.simpleH hd (f.wNeg_bound _)
  have hh := (hiF.both hiH).both hiN
  rw [show (1:ℝ)+1+1 = 3 by norm_num] at hh
  apply hh.imp
  intro ω h
  refine ⟨?_,?_,?_⟩
  · intro e he
    have hu := h.1.1 e he
    rw [f.idealF he,mul_one] at hu
    exact hu
  · intro e he
    have hu := h.1.2 e he
    rw [f.idealH he,mul_one] at hu
    exact hu
  · intro e he
    have hu := (abs_le.mp (h.2 e he)).2
    rw [f.idealNeg he] at hu
    have hk := mul_le_mul_of_nonneg_right
      (f.scale.loose.trans (error_unit f.scale))
      (Nat.cast_nonneg (Scale.rows R) : (0:ℝ) ≤ _)
    change (∑ i, value f.wNeg (fun x => T.bit i x ω) e) ≤ _
    linarith only [hu,hk]

end Zero.Frame

end

end SpectralFactors
