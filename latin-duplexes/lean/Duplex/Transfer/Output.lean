module

public import Duplex.Transfer.Principal
public import Duplex.Selection.Link

@[expose] public section

/-!
# The weights in accordance with the phases

`Output O f T ρ q` contains all the properties of the final weights `q`, for the output `O` of the selection, a centre `f`, a patch `T`
and a density `ρ`. The remaining domain is `trim L (dom K P) (full L P.X T)`, where `full L P.X T` are the letters off `P.X` at which the
patch has degree two. The remaining degree at `v` is `cap L T v = 2 - deg L T v`.
-/

namespace Duplex.Transfer
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)}

structure Output (O : Selection.Output K hL E η Q J h F₀ I) (f : Cell n) (T : Finset (Cell n)) (ρ q : Cell n → ℝ) : Prop where
  centre : f ∈ O.last.F
  /-- The patch has no cell in the domain. Its degrees are at most two, and two at the removed letters. -/
  disjoint : Disjoint T (dom K O.last)
  hole : Hole L O.last.X T
  few : (#(full L O.last.X T) : ℝ) ≤ n ^ᵣ (E.s O.sel.m - E.b / 10)
  density : Density L K.act K.H ρ
  low : ∀ e ∈ K.H, n ^ᵣ (-E.l) ≤ ρ e
  /-- The weights live on the remaining domain, and have the remaining degree as sum at every letter. -/
  off : ∀ e ∉ trim L (dom K O.last) (full L O.last.X T), q e = 0
  sum : ∀ v, ∑ e with v ∈ latin L e, q e = cap L T v
  ge : ∀ e ∈ trim L (dom K O.last) (full L O.last.X T), n ^ᵣ (-1 - 9 * E.l) ≤ q e
  le : ∀ e, q e ≤ n ^ᵣ (-1 + 22 * E.l)
  form : ∀ e ∈ trim L (main K O.last) (full L O.last.X T), |q e - shape L T ρ e| ≤ n ^ᵣ (-1 - E.γ / 2)
  /-- **The congruences**, for the corrected phases of the last list and their lifts. -/
  phases : ∀ i < O.final.p, ‖((∑ e, q e * O.final.F.sect (O.final.δ i) e : ℝ) : UnitAddCircle) -
    ∑ v, cap L T v • O.final.F.corr (O.final.φ i) (O.final.δ i) v‖ ≤ n ^ᵣ (-20)

namespace Output

variable {O : Selection.Output K hL E η Q J h F₀ I} {f : Cell n} {T : Finset (Cell n)} {ρ q : Cell n → ℝ}

theorem nonneg (W : Output O f T ρ q) (H : Setting K E η Q J h) (e : Cell n) : 0 ≤ q e := by
  by_cases he : e ∈ trim L (dom K O.last) (full L O.last.X T)
  · exact (H.large.pos _).le.trans (W.ge e he)
  · rw [W.off e he]

end Output

end

end Duplex.Transfer
