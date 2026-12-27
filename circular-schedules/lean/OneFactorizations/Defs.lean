module

public import OneFactorizations.Tests

@[expose] public section

/-!
# The objects of the proof

`Z`, colourings, the sequential law `Q`, the uniform law on prefixes, the relative entropy `K`,
the uniform regular graph averages, the block size `b`, the cyclic word counts `X_w`.
-/

namespace OneFactorizations

open Finset Equiv
open scoped Classical

noncomputable section

variable {N k m L : ℕ}

/-- The number of perfect matchings of `G`. -/
def Z (G : SimpleGraph (Fin N)) : ℕ := ((matchings N).filter fun σ => ∀ v, G.Adj v (σ v)).card

/-- `k` pairwise disjoint perfect matchings of `K_N`, in order. -/
def IsPartial (F : Fin k → Perm (Fin N)) : Prop :=
  (∀ i, IsMatching (F i)) ∧ Pairwise fun i j => Apart (F i) (F j)

/-- The union of the colours of `F` whose index lies in `S`. -/
def colourGraphOn (F : Fin k → Perm (Fin N)) (S : Finset (Fin k)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => ∃ i ∈ S, F i u = v

/-- The union of all the colours of `F`. -/
def colourGraph (F : Fin k → Perm (Fin N)) : SimpleGraph (Fin N) := colourGraphOn F univ

/-- The graph which remains once the colours of `F` have been removed from `K_N`. -/
def rem (F : Fin k → Perm (Fin N)) : SimpleGraph (Fin N) := (colourGraph F)ᶜ

/-- `Col(G)` with `j` colours: ordered decompositions of `G` into `j` perfect matchings. -/
def Col (j : ℕ) (G : SimpleGraph (Fin N)) : ℕ :=
  (univ.filter fun F : Fin j → Perm (Fin N) =>
    IsPartial F ∧ ∀ u v, G.Adj u v ↔ ∃ i, F i u = v).card

/-- All tuples of `L` disjoint matchings (for `L = N - 1`: the one-factorizations). -/
def facts (N L : ℕ) : Finset (Fin L → Perm (Fin N)) := univ.filter IsPartial

/-- Average over `facts N L`. For `L = N - 1` this is the expectation `E_*`. -/
def avgF (N L : ℕ) (g : (Fin L → Perm (Fin N)) → ℝ) : ℝ := (∑ F ∈ facts N L, g F) / (facts N L).card

/-- Average over the unions `H_j` of a uniform `j`-element set of colours of `F`. -/
def avgSub (j : ℕ) (F : Fin L → Perm (Fin N)) (g : SimpleGraph (Fin N) → ℝ) : ℝ :=
  (∑ S ∈ powersetCard j (univ : Finset (Fin L)), g (colourGraphOn F S)) /
    (powersetCard j (univ : Finset (Fin L))).card

/-- The first `i` colours of a prefix. -/
def pre (σ : Fin k → Perm (Fin N)) (i : Fin k) : Fin i → Perm (Fin N) :=
  fun t => σ (Fin.castLE i.isLt.le t)

/-- Probability of the prefix `σ` under the sequential law `Q` (uniform available matching at every
step). The missing mass is the probability of failure. -/
def qW (σ : Fin k → Perm (Fin N)) : ℝ :=
  if IsPartial σ then ∏ i : Fin k, (Z (rem (pre σ i)) : ℝ)⁻¹ else 0

/-- Probability of the prefix `σ` under the uniform law `P_*` on one-factorizations. -/
def pStar (σ : Fin k → Perm (Fin N)) : ℝ :=
  if IsPartial σ then (Col (N - 1 - k) (rem σ) : ℝ) / (facts N (N - 1)).card else 0

/-- `E_*` of a function of the first `k` colours. -/
def Epre (N k : ℕ) (g : (Fin k → Perm (Fin N)) → ℝ) : ℝ := ∑ σ, pStar σ * g σ

/-- The relative entropy of the first `k` colours under `P_*` relative to `Q`. -/
def Kent (N k : ℕ) : ℝ := ∑ σ : Fin k → Perm (Fin N), pStar σ * Real.log (pStar σ / qW σ)

/-- The `j`-regular graphs on `Fin N`. -/
def regs (N j : ℕ) : Finset (SimpleGraph (Fin N)) :=
  univ.filter fun G => ∀ v, (univ.filter (G.Adj v)).card = j

/-- `E_{μ_j}`. -/
def Emu (N j : ℕ) (g : SimpleGraph (Fin N) → ℝ) : ℝ := (∑ G ∈ regs N j, g G) / (regs N j).card

/-- `z_j = E_{μ_j} Z`. -/
def zbar (N j : ℕ) : ℝ := Emu N j fun G => (Z G : ℝ)

/-- `P_j = ∏_{i ≤ j} z_i`. -/
def Pz (N j : ℕ) : ℝ := ∏ i ∈ Icc 1 j, zbar N i

/-- `f_j(G) = Col(G) / P_j`. -/
def ff (N j : ℕ) (G : SimpleGraph (Fin N)) : ℝ := (Col j G : ℝ) / Pz N j

/-- The block size `b = ⌊N^{1/200}⌋`, `N = 2n`. -/
def bsize (n : ℕ) : ℕ := ⌊((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200)⌋₊

/-- A cyclic word: `len` positions, `letters` letters. -/
structure Word where
  len : ℕ
  letters : ℕ
  letter : Fin len → Fin letters

/-- The admissible words: length at least three, cyclically adjacent letters distinct,
every letter occurring at least twice. -/
def Word.Admissible (w : Word) : Prop :=
  3 ≤ w.len ∧ (∀ t, w.letter t ≠ w.letter (finRotate w.len t)) ∧
    ∀ c, 2 ≤ (univ.filter fun t => w.letter t = c).card

/-- `X_w(F)`: injective cycles with the colours of `w`, averaged over the assignments of colours. -/
def Xw (w : Word) (F : Fin L → Perm (Fin N)) : ℝ :=
  (∑ a : Fin w.letters ↪ Fin L,
      ((univ.filter fun x : Fin w.len ↪ Fin N =>
        ∀ t, F (a (w.letter t)) (x t) = x (finRotate w.len t)).card : ℝ)) /
    Fintype.card (Fin w.letters ↪ Fin L)

end

end OneFactorizations
