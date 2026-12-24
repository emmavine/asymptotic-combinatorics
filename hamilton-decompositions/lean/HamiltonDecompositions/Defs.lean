module

public import HamiltonDecompositions.Statement
public import TwoFactorizations.Glue
public import TwoFactorizations.Steps

/-!
# The objects of the proof

A colour is a Hamilton cycle of `K_N`, that is, an element of `hams N`, the connected graphs of `regs N 2`. The names
are those of the project `twoFactorizations`, in the namespace `HamiltonDecompositions`; every object which does not
depend on the class of the colours (`unionOn`, `union`, `rem`, `pre`, `avgSub`, `bsize`, `Xw`, `Word`, `pdens`,
`NormBound`) is the one of that project.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset
open OneFactorizations (regs Emu Ymat Word)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw)
open scoped Classical

noncomputable section

variable {N n k m L : ℕ}

/-- The Hamilton cycles of `K_N`, as graphs. -/
def hams (N : ℕ) : Finset (SimpleGraph (Fin N)) := (regs N 2).filter fun C => C.Connected

/-- The number of Hamilton cycles of `G`. -/
def Z (G : SimpleGraph (Fin N)) : ℕ := ((hams N).filter fun F => F ≤ G).card

/-- `k` pairwise edge-disjoint Hamilton cycles of `K_N`, in order. -/
def IsPartial (F : Fin k → SimpleGraph (Fin N)) : Prop :=
  (∀ i, F i ∈ hams N) ∧ Pairwise fun i j => Disjoint (F i) (F j)

/-- `HD(G)` with `j` colours: ordered decompositions of `G` into `j` Hamilton cycles. -/
def Col (j : ℕ) (G : SimpleGraph (Fin N)) : ℕ :=
  (univ.filter fun F : Fin j → SimpleGraph (Fin N) => IsPartial F ∧ union F = G).card

/-- All `L`-tuples of disjoint Hamilton cycles (for `N = 2n+1` and `L = n`: the Hamilton decompositions). -/
def facts (N L : ℕ) : Finset (Fin L → SimpleGraph (Fin N)) := univ.filter IsPartial

/-- Average over `facts N L`. For `N = 2n+1`, `L = n` this is the expectation `E_U`. -/
def avgF (N L : ℕ) (g : (Fin L → SimpleGraph (Fin N)) → ℝ) : ℝ := (∑ F ∈ facts N L, g F) / (facts N L).card

/-- Probability of the prefix `σ` under the sequential law `Q` (uniform available Hamilton cycle at every step).
The missing mass is the probability of failure. -/
def qW (σ : Fin k → SimpleGraph (Fin N)) : ℝ :=
  if IsPartial σ then ∏ i : Fin k, (Z (rem (pre σ i)) : ℝ)⁻¹ else 0

/-- Probability of the prefix `σ` under the uniform law `U` on the ordered Hamilton decompositions of `K_{2n+1}`. -/
def pStar (σ : Fin k → SimpleGraph (Fin (2 * n + 1))) : ℝ :=
  if IsPartial σ then (Col (n - k) (rem σ) : ℝ) / (facts (2 * n + 1) n).card else 0

/-- `E_U` of a function of the first `k` colours. -/
def Epre (n k : ℕ) (g : (Fin k → SimpleGraph (Fin (2 * n + 1))) → ℝ) : ℝ := ∑ σ, pStar σ * g σ

/-- The relative entropy of the first `k` colours under `U` relative to `Q`. -/
def Kent (n k : ℕ) : ℝ :=
  ∑ σ : Fin k → SimpleGraph (Fin (2 * n + 1)), pStar σ * Real.log (pStar σ / qW σ)

/-- `z_{2j} = E_{μ_{2j}} Z`, for the uniform `2j`-regular graph on `N` vertices. -/
def zbar (N j : ℕ) : ℝ := Emu N (2 * j) fun G => (Z G : ℝ)

/-- `P_{2j} = ∏_{i ≤ j} z_{2i}`. -/
def Pz (N j : ℕ) : ℝ := ∏ i ∈ Icc 1 j, zbar N i

/-- `f_{2j}(G) = HD(G) / P_{2j}`. -/
def ff (N j : ℕ) (G : SimpleGraph (Fin N)) : ℝ := (Col j G : ℝ) / Pz N j

end

end HamiltonDecompositions
