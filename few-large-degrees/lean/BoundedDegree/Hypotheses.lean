module

public import BoundedDegree.Defs

@[expose] public section

/-!
# The four analytic ingredients, as named statements

One statement per part of the article; each is proved in another file.

* `SmallLists` (part of Proposition 3.4, section 4): lists of factors of one degree, total degree `≤ 4b`.
* `RegularCount` (Proposition 3.3, section 4): the number of regular graphs.
* `BlockEstimate` (Proposition 3.5, section 5): second moment of a block of factors of one degree.
* `LocalEstimate` (Theorem 3.2, sections 6 to 9): the number of `a`-factors of a random `j`-regular graph.

Note on `SmallLists`: the hypothesis `1 ≤ m` is needed. For the empty list the count is `1` while
`B(N-1, 0) Φ(∅) = c`, because `c^(0-1) = 1` with natural subtraction.
-/

namespace BoundedDegree

open Finset

noncomputable section

/-- `b = ⌊N^(1/200)⌋`. -/
def bN (N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 200)⌋₊

/-- **Proposition 3.3.** `N_s = (1+o(1)) B(N-1, s)` for `1 ≤ s ≤ N-2`. -/
def RegularCount : Prop :=
  ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : ℕ, 1 ≤ s → s ≤ N - 2 → Even (N * s) →
    |((regs N s).card : ℝ) / Bf N (N - 1) s - 1| ≤ ε

/-- The list of `n` colours of degree `σ`. -/
abbrev cst (n σ : ℕ) : Fin n → ℕ := fun _ => σ

/-- **Proposition 3.4**, restricted to what section 3 uses: lists of `m` edge-disjoint factors of one and the same
degree `σ`, of total degree at most `4 b`. (The article states it for mixed degrees and total degree `≤ N^(1/10)`.) -/
def SmallLists : Prop :=
  ∀ (Δ : ℕ), ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (m σ : ℕ), 1 ≤ m → 1 ≤ σ → σ ≤ Δ →
    Even (N * σ) → m * σ ≤ 4 * bN N →
      |((lists N (cst m σ) univ).card : ℝ) / (Bf N (N - 1) (m * σ) * phiJ N (cst m σ) univ) - 1| ≤ ε

/-- **Proposition 3.5**, for blocks of `k` colours of degree `σ ≤ Δ`, of total degree `s = kσ`.
First part: `E |f - 1| = o(1)` and `E f² = 1 + o(1)` under the uniform `s`-regular graph, `b ≤ s ≤ 4b`.
Second part: two disjoint blocks under the uniform law on lists of the `2k` factors. -/
def BlockEstimate : Prop :=
  ∀ (Δ : ℕ), ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (k σ : ℕ), 1 ≤ σ → σ ≤ Δ → Even (N * σ) →
    bN N ≤ k * σ → k * σ ≤ 4 * bN N →
      (avg (regs N (k * σ)) (fun H => |fJ (cst k σ) univ H - 1|) ≤ ε ∧
        avg (regs N (k * σ)) (fun H => fJ (cst k σ) univ H ^ 2) ≤ 1 + ε) ∧
      (2 * (k * σ) ≤ 4 * bN N →
        avg (lists N (cst (k + k) σ) univ) (fun F =>
          fJ (cst (k + k) σ) (univ.map (Fin.castAddEmb k)) (unionG (univ.map (Fin.castAddEmb k)) F) *
          fJ (cst (k + k) σ) (univ.map (Fin.natAddEmb k)) (unionG (univ.map (Fin.natAddEmb k)) F)) ≤ 1 + ε)

/-- The exponent of the moment: `λ = j^(1+e)`. -/
def lam (e : ℝ) (j : ℕ) : ℝ := (j : ℝ) ^ (1 + e)

/-- **Theorem 3.2** (local estimate). -/
def LocalEstimate : Prop :=
  ∀ Δ : ℕ, ∃ (C ω e : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < e ∧ e < ω ∧ ∀ N ≥ N₀, ∀ (j a : ℕ), bN N ≤ j → j ≤ N - 1 →
    1 ≤ a → a ≤ Δ → Even (N * j) → Even (N * a) →
      avg (regs N j) (fun G => |Xv j a G - 1|) ≤ C * (j : ℝ) ^ (-(1 + ω)) ∧
      avg (regs N j) (fun G => Xv j a G ^ lam e j) ≤ 1 + C * lam e j * (j : ℝ) ^ (-(1 + ω))

end

end BoundedDegree
