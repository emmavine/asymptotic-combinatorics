module

public import MixedDegree.Statement
public import BoundedDegree.Hypotheses

@[expose] public section

/-!
# Lemma M: the second moment with mixed degrees

`MixedSecondMoment` is the upper bound of Lemma M with its two-list version (XI.7).
A list `a : Fin m → ℕ` is any list of positive degrees; no bound on a single degree, only on the total `s`.

* one list: `E f² ≤ 1 + o(1)` under the uniform `s`-regular graph, `b ≤ s ≤ N^(1/100)`;
* two lists of totals `≥ b`, of joint total `≤ N^(1/100)`: under the uniform list of all the factors (edge-disjoint),
  `E (f₁ f₂) ≤ 1 + o(1)`.

The first moment `E f → 1` is not part of the statement: it follows from the counts of lists (`FirstMoment.lean`).
-/

namespace MixedDegree

open Finset BoundedDegree

def MixedSecondMoment : Prop :=
  ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) → (∀ i, Even (N * a i)) → bN N ≤ ∑ i, a i →
      ((∑ i, a i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) →
        avg (regs N (∑ i, a i)) (fun H => fJ a univ H ^ 2) ≤ 1 + ε) ∧
    (∀ (m₁ m₂ : ℕ) (a₁ : Fin m₁ → ℕ) (a₂ : Fin m₂ → ℕ), (∀ i, 0 < a₁ i) → (∀ i, 0 < a₂ i) →
      (∀ i, Even (N * a₁ i)) → (∀ i, Even (N * a₂ i)) → bN N ≤ ∑ i, a₁ i → bN N ≤ ∑ i, a₂ i →
      ((∑ i, a₁ i + ∑ i, a₂ i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) →
        avg (lists N (Fin.append a₁ a₂) univ) (fun F =>
          fJ (Fin.append a₁ a₂) (univ.map (Fin.castAddEmb m₂)) (unionG (univ.map (Fin.castAddEmb m₂)) F) *
          fJ (Fin.append a₁ a₂) (univ.map (Fin.natAddEmb m₁)) (unionG (univ.map (Fin.natAddEmb m₁)) F)) ≤ 1 + ε)

end MixedDegree
