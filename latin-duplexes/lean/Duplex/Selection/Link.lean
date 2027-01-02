module

public import Duplex.Selection.Main
public import Duplex.Signature.Main
public import Duplex.Exchange.Main

@[expose] public section

/-!
# Choice of a centre of the output

If the excluded centres are few, some centre with bounded weights is not excluded.
-/

namespace Duplex.Selection
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)}

/-- The last layer. -/
abbrev Output.final (O : Output K hL E η Q J h F₀ I) : Signature.Layer n E η Q (E.γ / 2) (atom E η) J (E.s O.sel.m) :=
  O.layers.layer O.sel.m le_rfl

/-- The centre `f` has bounded weights on the cells outside the core. -/
def Output.Fit (O : Output K hL E η Q J h F₀ I) (f : Cell n) : Prop :=
  Plan.Fits L O.last.F (side K O.last) (extra K O.last) (1 / (n ^ᵣ E.l) ^ 7) ((n ^ᵣ E.l) ^ 20) (1 / n ^ᵣ E.l)
    (small K E O.last O.final.δ O.final.p) (Plan.measure (main K O.last) (direction K O.last h)) f

/-- **The choice of the centre**, outside any small set. -/
theorem Output.exists_centre (O : Output K hL E η Q J h F₀ I) (H : Setting K E η Q J h) {Bad : Finset (Cell n)}
    (hB : (#Bad : ℝ) ≤ n ^ᵣ (2 - 3 / 4 * E.u)) : ∃ f ∈ O.last.F, f ∉ Bad ∧ O.Fit f := by
  classical
  have hη := H.margin
  have h1 : (3 : ℝ) * #Bad ≤ #O.last.F :=
    (H.large.le_const_mul (by linarith [H.Q_large]) hB (Nat.cast_nonneg _) (by expo E)).trans O.sizes.card_F
  have h2 := O.sizes.F_pos H
  by_contra! hc
  have h3 : #O.last.F ≤ 2 * #Bad := O.fits.trans (Nat.mul_le_mul_left _ (card_le_card fun f hf => by
    obtain ⟨h4, h5⟩ := mem_sub_part.mp hf
    by_contra h6
    exact hc f h4 h6 h5))
  have h4 : (#O.last.F : ℝ) ≤ 2 * #Bad := by exact_mod_cast h3
  have h5 : (0 : ℝ) ≤ #Bad := Nat.cast_nonneg _
  linarith

end

end Duplex.Selection
