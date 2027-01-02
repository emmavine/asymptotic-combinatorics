module

public import Duplex.Selection.Spread
public import Duplex.Signature.Data

@[expose] public section

/-!
# The output of the selection

`Output` contains the layers in the form needed for the exchanges (`sel`) and for the signatures (`layers`). The last population `last`
gives the last frame, `frame K last`. For at least half of its centres there are bounded weights on the cells outside the core. The list
of phases of the last layer is closed, and the norms do not drop when few more stars are removed.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n}

open Classical in
structure Output (K : Core L) (hL : Duplex.IsLatin L) (E : Exps) (η Q : ℝ) (J : ℕ) (h : Cell n → ℝ) (F₀ : Finset (Cell n))
    (I : Finset (Letter n)) where
  sel : Exchange.Selection (Exchange.ofLatin hL) E
  layers : Signature.Layers sel η Q (E.γ / 2) (atom E η) J
  /-- The last centres, and all removed cells and letters. -/
  last : Pop n
  F_eq : sel.F = last.F
  X_eq : sel.Xs = last.X
  R_eq : sel.R sel.m = last.R
  R_sub : ∀ i ≤ sel.m, sel.R i ⊆ last.R
  frame_eq : (layers.layer sel.m le_rfl).F = frame K last
  hot_eq : (layers.layer sel.m le_rfl).hot = K.hot
  ref_eq : (layers.layer sel.m le_rfl).ρ = K.ref
  gap_eq : (layers.layer sel.m le_rfl).g = refGap
  /-- The centres are among the given ones, and the imposed letter is removed in the first layer. -/
  centres : last.F ⊆ F₀
  imposed : I ⊆ sel.X 0
  sizes : Sizes K E last
  /-- On the principal domain the small lifts are multiples of the direction. -/
  line : ∀ z ∈ small K E last (layers.layer sel.m le_rfl).δ (layers.layer sel.m le_rfl).p,
    ∃ c : ℝ, ∀ e ∈ main K last, z e = c * direction K last h e
  /-- **Half of the centres have bounded weights.** -/
  fits : #last.F ≤ 2 * #{f ∈ last.F | Plan.Fits L last.F (side K last) (extra K last) (1 / (n ^ᵣ E.l) ^ 7) ((n ^ᵣ E.l) ^ 20)
    (1 / n ^ᵣ E.l) (small K E last (layers.layer sel.m le_rfl).δ (layers.layer sel.m le_rfl).p)
    (Plan.measure (main K last) (direction K last h)) f}
  /-- **The norms do not drop** when the stars of few letters are removed. -/
  resist : ∀ A : Finset (Letter n), (#A : ℝ) ≤ n ^ᵣ (E.s sel.m - E.b / 10) → ∀ x : Fin (layers.layer sel.m le_rfl).p → ℝ,
    qnorm L (dom K last) (comb (layers.layer sel.m le_rfl).δ _ x) ≤
      2 * qnorm L {e ∈ dom K last | Disjoint (latin L e) A} (comb (layers.layer sel.m le_rfl).δ _ x)
  /-- Every phase of small quadratic cost is close to a word of the list. -/
  closed : Closed L (dom K last) (layers.layer sel.m le_rfl).φ (layers.layer sel.m le_rfl).p (n ^ᵣ (E.s sel.m - E.b / 10))
    (n ^ᵣ (1 + E.γ / 5))

end

end Duplex.Selection
