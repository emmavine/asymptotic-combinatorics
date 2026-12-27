module

public import TwoFactorizations.Statement
public import OneFactorizations.CentredMoments.Conc
public import OneFactorizations.ColourNorm.NormColours
public import OneFactorizations.Entropy.Xw
public import OneFactorizations.GaussEstimate.Tail
public import OneFactorizations.MeanBound.Count
public import OneFactorizations.MeanBound.Dense
public import OneFactorizations.MeanExpansion.Main
public import OneFactorizations.MiddleDegree.Main
public import OneFactorizations.SmallBlocks.TwoBlocks

/-!
# The objects of the proof

A colour is a 2-factor of `K_N`, that is, an element of `regs N 2`, where `regs N r` is the set of `r`-regular
graphs on `Fin N` of the library `OneFactorizations`. The regular graphs of the proof have degree `2 j`; `j` counts
the colours. On `K_{2n+1}` there are `n` colours and the density is `p = j / n`.
-/

@[expose] public section

namespace TwoFactorizations

open Finset
open OneFactorizations (regs Emu Ymat Word)
open scoped Classical

noncomputable section

variable {N n k m L : ℕ}

/-- The number of 2-factors of `G`. -/
def Z (G : SimpleGraph (Fin N)) : ℕ := ((regs N 2).filter fun F => F ≤ G).card

/-- `k` pairwise edge-disjoint 2-factors of `K_N`, in order. -/
def IsPartial (F : Fin k → SimpleGraph (Fin N)) : Prop :=
  (∀ i, F i ∈ regs N 2) ∧ Pairwise fun i j => Disjoint (F i) (F j)

/-- The union of the colours of `F` whose index lies in `S`. -/
def unionOn (F : Fin k → SimpleGraph (Fin N)) (S : Finset (Fin k)) : SimpleGraph (Fin N) := ⨆ i ∈ S, F i

/-- The union of all the colours of `F`. -/
def union (F : Fin k → SimpleGraph (Fin N)) : SimpleGraph (Fin N) := unionOn F univ

/-- The graph which remains once the colours of `F` have been removed from `K_N`. -/
def rem (F : Fin k → SimpleGraph (Fin N)) : SimpleGraph (Fin N) := (union F)ᶜ

/-- `Col₂(G)` with `j` colours: ordered decompositions of `G` into `j` 2-factors. -/
def Col (j : ℕ) (G : SimpleGraph (Fin N)) : ℕ :=
  (univ.filter fun F : Fin j → SimpleGraph (Fin N) => IsPartial F ∧ union F = G).card

/-- All `L`-tuples of disjoint 2-factors (for `N = 2n+1` and `L = n`: the two-factorizations). -/
def facts (N L : ℕ) : Finset (Fin L → SimpleGraph (Fin N)) := univ.filter IsPartial

/-- Average over `facts N L`. For `N = 2n+1`, `L = n` this is the expectation `E_U`. -/
def avgF (N L : ℕ) (g : (Fin L → SimpleGraph (Fin N)) → ℝ) : ℝ := (∑ F ∈ facts N L, g F) / (facts N L).card

/-- Average over the unions of a uniform `j`-element set of colours of `F`. -/
def avgSub (j : ℕ) (F : Fin L → SimpleGraph (Fin N)) (g : SimpleGraph (Fin N) → ℝ) : ℝ :=
  (∑ S ∈ powersetCard j (univ : Finset (Fin L)), g (unionOn F S)) /
    (powersetCard j (univ : Finset (Fin L))).card

/-- The first `i` colours of a prefix. -/
def pre (σ : Fin k → SimpleGraph (Fin N)) (i : Fin k) : Fin i → SimpleGraph (Fin N) :=
  fun t => σ (Fin.castLE i.isLt.le t)

/-- Probability of the prefix `σ` under the sequential law `Q` (uniform available 2-factor at every step).
The missing mass is the probability of failure. -/
def qW (σ : Fin k → SimpleGraph (Fin N)) : ℝ :=
  if IsPartial σ then ∏ i : Fin k, (Z (rem (pre σ i)) : ℝ)⁻¹ else 0

/-- Probability of the prefix `σ` under the uniform law `U` on ordered two-factorizations of `K_{2n+1}`. -/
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

/-- `f_{2j}(G) = Col₂(G) / P_{2j}`. -/
def ff (N j : ℕ) (G : SimpleGraph (Fin N)) : ℝ := (Col j G : ℝ) / Pz N j

/-- The block size `b = ⌊N^{1/200}⌋`, `N = 2n + 1`. -/
def bsize (n : ℕ) : ℕ := ⌊((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200)⌋₊

/-- The admissible cyclic words: length at least three, every letter occurring at least twice. Two cyclically
adjacent letters may be equal: a 2-factor contains cycles. -/
def Admissible (w : Word) : Prop :=
  3 ≤ w.len ∧ ∀ c, 2 ≤ (univ.filter fun t => w.letter t = c).card

/-- `X_w(F)`: injective cycles with the colours of `w`, averaged over the injective assignments of colours. -/
def Xw (w : Word) (F : Fin L → SimpleGraph (Fin N)) : ℝ :=
  (∑ a : Fin w.letters ↪ Fin L,
      ((univ.filter fun x : Fin w.len ↪ Fin N =>
        ∀ t, (F (a (w.letter t))).Adj (x t) (x (finRotate w.len t))).card : ℝ)) /
    Fintype.card (Fin w.letters ↪ Fin L)

end

end TwoFactorizations
