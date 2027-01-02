module

public import Duplex.Law.Phases
public import Duplex.Law.Regularity

@[expose] public section

/-!
# The conditions of the analytic part

The law on the copies satisfies the three conditions `Signs.Inputs`, when the constant `Q` exceeds a number which depends on the constants
`c` and `δ` of the analytic part only.
-/

namespace Duplex.Law
open Finset Duplex.Dense Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n m : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Selection.Output K hL E η Q J h F₀ I} {f : Cell n} {T : Finset (Cell n)}
  {ρ q : Cell n → ℝ}

/-- **Main result of this part.** -/
theorem law_inputs (H : Setting K E η Q J h) (W : Transfer.Output O f T ρ q) (ℓ : Lettering L T m) {t c δ : ℝ} (hN : 0 < E.N₀)
    (ht0 : 0 < t) (ht : t ≤ lawGap / 100) (hc : 0 < c) (hδ : 0 < δ) (hQ : 10 ^ 22 + 10 ^ 12 / c + 36 / δ ≤ Q) :
    Signs.Inputs lawGap t c (n ^ᵣ (23 * E.l)) ((m : ℝ) ^ (-(1 / (E.N₀ : ℝ)))) δ (ℓ.law q) := by
  have h1 : 0 < 10 ^ 12 / c := by positivity
  have h2 : 0 < 36 / δ := by positivity
  have hR := law_regular H W ℓ (by linarith)
  exact ⟨hR, law_phases H W ℓ hc (by linarith) (by linarith) hN hR, law_coherent H W ℓ ht0 ht hδ (by linarith) (by linarith) hR⟩

end

end Duplex.Law
