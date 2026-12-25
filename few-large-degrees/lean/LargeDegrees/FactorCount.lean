module

public import LargeDegrees.Final

@[expose] public section

/-!
# The number of `d`-factors of a regular graph of small spectral norm (theorem P of the article)

`Z_d(H) = Zf H d` is the number of `d`-factors of `H`, and `B(s,d) = Bf N s d = c W(s) / (W(d) W(s-d))`, with
`W(s) = (s! / s^(s/2))^N` and `c = √2 e^(1/4)`. `SpecBound H (specT N)` says that `|xᵀAx| ≤ √N (log N) |x|²` for every
`x` with `∑ x = 0`. Let `ω : ℕ → [1, ∞)` with `ω(N) = o(log N)`. Uniformly over the `s`-regular graphs `H` on `N`
vertices satisfying this and over `d` with `d, s - d ≥ N/ω(N)` and `N d` even:

* `TheoremP`: `|Z_d(H) / B(s,d) - 1| ≤ ε / ω(N)` for `N` large;
* `TheoremPRate`: `|Z_d(H) / B(s,d) - 1| ≤ N^(-1/10)` for `N` large.
-/

namespace LargeDegrees

open Finset BoundedDegree Spectral
open scoped Classical

/-- A regular graph on `N > 0` vertices has degree at most `N - 1`, and `N s` is even. -/
lemma regular_sizes {N s : ℕ} {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 0 < N) :
    s ≤ N - 1 ∧ Even (N * s) := by
  constructor
  · have := Spectral.lt_of_regular hN hH
    omega
  · have h := Spectral.two_card_edges hH
    exact ⟨H.edgeFinset.card, by omega⟩

theorem theoremP : TheoremP := by
  intro ω hω ε hε
  obtain ⟨N₀, h⟩ := importedFactorCount ω hω ε hε
  refine ⟨max N₀ 1, fun N hN s d hNd hd hsd H hH hsp => ?_⟩
  obtain ⟨a, b⟩ := regular_sizes hH (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hN))
  exact h N (le_trans (le_max_left _ _) hN) s d a b hNd hd hsd H (mem_regs.2 hH) hsp

theorem theoremPRate : TheoremPRate := by
  intro ω hω
  obtain ⟨N₀, h⟩ := Box.rate_of Box.locBox Box.repBox Box.propB Box.xiBound ω hω
  refine ⟨max N₀ 1, fun N hN s d hNd hd hsd H hH hsp => ?_⟩
  obtain ⟨a, _⟩ := regular_sizes hH (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hN))
  exact h N (le_trans (le_max_left _ _) hN) s d a hNd hd hsd H (mem_regs.2 hH) hsp

end LargeDegrees
