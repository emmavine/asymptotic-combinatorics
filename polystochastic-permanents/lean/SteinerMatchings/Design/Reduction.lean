module

public import SteinerMatchings.Laws.Forms
public import SteinerMatchings.Localization.Integral

@[expose] public section

/-! Two finite identities suffice for exact extraction after deleting points. -/

namespace SteinerMatchings.Design

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Function

variable {d n k h : ℕ} {E : System n}

/-- The block slots, followed by the free slots. -/
abbrev Slots (d k h : ℕ) := (Fin k × Fin d) ⊕ Fin h

/-- All point labels in the block slots. -/
def labels (v : Fin k → Word d n) (p : Fin k × Fin d) : Fin n := v p.1 p.2

/-- The joint word of ordered blocks and the remaining free labels. -/
def joint (v : Fin k → Word d n) (u : Word h n) : Slots d k h → Fin n :=
  Sum.elim (labels v) u

/-- Weight surviving the square-free test on the available coordinates. -/
def retained (w : Laws.Table d n) (D : Finset (Fin n)) (v : Fin k → Word d n) (u : Word h n) :
    ℝ := if univ.image (joint v u) = Dᶜ then ∏ i, w (v i) else 0

def mass (w : Laws.Table d n) (D : Finset (Fin n)) (k h : ℕ) : ℝ :=
  ∑ v : Fin k → Word d n, ∑ u : Word h n, retained w D v u

def Integrated (w : Laws.Table d n) (D : Finset (Fin n)) (k h : ℕ) : Prop :=
  Localization.bracket (n - D.card) (Laws.power w k h) (Laws.test D) =
    ((mass w D k h / ((n - D.card).factorial : ℝ) : ℝ) : ℂ)

def Counted (d : ℕ) (E : System n) (D : Finset (Fin n)) (k h : ℕ) : Prop :=
  mass (Laws.completion d E) D k h =
    (h.factorial : ℝ) * ((k.factorial : ℝ) * ((count E D k : ℝ) *
      ((d.factorial : ℝ) * ((n + 1 - d : ℕ) : ℝ))^k))

theorem extraction_of {D : Finset (Fin n)} (hk : d * k + h + D.card = n)
    (hi : Integrated (Laws.completion d E) D k h) (hc : Counted d E D k h) :
    Localization.bracket (n - D.card) (Laws.power (Laws.completion d E) k h) (Laws.test D) =
      (((count E D k : ℝ) / mainTerm d n D.card k : ℝ) : ℂ) := by
  have hd : d * k ≤ n - D.card := by omega
  have hh : h.factorial * (n - D.card).descFactorial (d * k) = (n - D.card).factorial := by
    simpa only [show n - D.card - d * k = h by omega] using Nat.factorial_mul_descFactorial hd
  have hf : (h.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero h
  unfold Integrated at hi
  unfold Counted at hc
  rw [hi, hc, mainTerm, ← hh, Nat.cast_mul, div_div_eq_mul_div]
  congr 1
  rw [mul_div_mul_left _ _ hf]
  ring

end

end SteinerMatchings.Design
