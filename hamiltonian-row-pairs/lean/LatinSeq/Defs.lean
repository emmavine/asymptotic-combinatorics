module

public import LatinSeq.Statement
public import OneFactorizations.Glue

@[expose] public section

/-!
# The objects of the proof

Transposition to `K_{n,n}` of `OneFactorizations/Defs.lean`, with the same names in the namespace `LatinSeq`.

* a perfect matching of `K_{n,n}` is a permutation of `Fin n` (columns to symbols), with no condition;
* a bipartite graph is a relation `Bip n = (Fin n → Fin n → Prop)`, columns first;
* `d = n` colours (the rows), degrees `0 ≤ j ≤ n`, density `p = j / n`.
-/

namespace LatinSeq

open Finset Equiv
open OneFactorizations (Apart)
open scoped Classical

noncomputable section

variable {n k m L : ℕ}

/-- A bipartite graph between the columns and the symbols. -/
abbrev Bip (n : ℕ) := Fin n → Fin n → Prop

/-- The number of perfect matchings of `G` (a permanent). -/
def Z (G : Bip n) : ℕ := (univ.filter fun σ : Perm (Fin n) => ∀ c, G c (σ c)).card

/-- `k` pairwise disjoint perfect matchings of `K_{n,n}`, in order: a `k × n` Latin rectangle. -/
def IsPartial (F : Fin k → Perm (Fin n)) : Prop := Pairwise fun i j => Apart (F i) (F j)

/-- The union of the rows of `F` whose index lies in `S`. -/
def colourGraphOn (F : Fin k → Perm (Fin n)) (S : Finset (Fin k)) : Bip n := fun c s => ∃ i ∈ S, F i c = s

/-- The union of all the rows of `F`. -/
def colourGraph (F : Fin k → Perm (Fin n)) : Bip n := colourGraphOn F univ

/-- The graph which remains once the rows of `F` have been removed from `K_{n,n}`. -/
def rem (F : Fin k → Perm (Fin n)) : Bip n := (colourGraph F)ᶜ

/-- `Col(G)` with `j` colours: ordered decompositions of `G` into `j` perfect matchings. -/
def Col (j : ℕ) (G : Bip n) : ℕ :=
  (univ.filter fun F : Fin j → Perm (Fin n) => IsPartial F ∧ ∀ c s, G c s ↔ ∃ i, F i c = s).card

/-- The `L × n` Latin rectangles (for `L = n`: the Latin squares). -/
def facts (n L : ℕ) : Finset (Fin L → Perm (Fin n)) := univ.filter IsPartial

/-- Average over `facts n L`. For `L = n` this is the expectation `E_*`. -/
def avgF (n L : ℕ) (g : (Fin L → Perm (Fin n)) → ℝ) : ℝ := (∑ F ∈ facts n L, g F) / (facts n L).card

/-- Average over the unions `H_j` of a uniform `j`-element set of rows of `F`. -/
def avgSub (j : ℕ) (F : Fin L → Perm (Fin n)) (g : Bip n → ℝ) : ℝ :=
  (∑ S ∈ powersetCard j (univ : Finset (Fin L)), g (colourGraphOn F S)) /
    (powersetCard j (univ : Finset (Fin L))).card

/-- The first `i` rows of a prefix. -/
def pre (σ : Fin k → Perm (Fin n)) (i : Fin k) : Fin i → Perm (Fin n) :=
  fun t => σ (Fin.castLE i.isLt.le t)

/-- Probability of the prefix `σ` under the sequential law `Q` (uniform available row at every step). -/
def qW (σ : Fin k → Perm (Fin n)) : ℝ :=
  if IsPartial σ then ∏ i : Fin k, (Z (rem (pre σ i)) : ℝ)⁻¹ else 0

/-- Probability of the prefix `σ` under the uniform law `P_*` on Latin squares. -/
def pStar (σ : Fin k → Perm (Fin n)) : ℝ :=
  if IsPartial σ then (Col (n - k) (rem σ) : ℝ) / (facts n n).card else 0

/-- `E_*` of a function of the first `k` rows. -/
def Epre (n k : ℕ) (g : (Fin k → Perm (Fin n)) → ℝ) : ℝ := ∑ σ, pStar σ * g σ

/-- The relative entropy of the first `k` rows under `P_*` relative to `Q`. -/
def Kent (n k : ℕ) : ℝ := ∑ σ : Fin k → Perm (Fin n), pStar σ * Real.log (pStar σ / qW σ)

/-- The `j`-regular bipartite graphs. -/
def regs (n j : ℕ) : Finset (Bip n) :=
  univ.filter fun G => (∀ c, (univ.filter (G c)).card = j) ∧ ∀ s, (univ.filter fun c => G c s).card = j

/-- `E_{μ_j}`. -/
def Emu (n j : ℕ) (g : Bip n → ℝ) : ℝ := (∑ G ∈ regs n j, g G) / (regs n j).card

/-- `z_j = E_{μ_j} Z`. -/
def zbar (n j : ℕ) : ℝ := Emu n j fun G => (Z G : ℝ)

/-- `P_j = ∏_{i ≤ j} z_i`. -/
def Pz (n j : ℕ) : ℝ := ∏ i ∈ Icc 1 j, zbar n i

/-- `f_j(G) = Col(G) / P_j`. -/
def ff (n j : ℕ) (G : Bip n) : ℝ := (Col j G : ℝ) / Pz n j

/-- The block size `b = ⌊n^{1/200}⌋`. -/
abbrev bsize (n : ℕ) : ℕ := blockSize n

/-- A cyclic word of even length `2 len`: the colours of a cycle `x_0 y_0 x_1 y_1 …` (columns `x`, symbols `y`).
The edge `x_t y_t` has the letter `up t`, the edge `x_{t+1} y_t` the letter `down t`. -/
structure Word where
  len : ℕ
  letters : ℕ
  up : Fin len → Fin letters
  down : Fin len → Fin letters

/-- The admissible words: at least four edges, adjacent edges have distinct letters, every letter occurs at least
twice. -/
def Word.Admissible (w : Word) : Prop :=
  2 ≤ w.len ∧ (∀ t, w.up t ≠ w.down t) ∧ (∀ t, w.down t ≠ w.up (finRotate w.len t)) ∧
    ∀ a, 2 ≤ (univ.filter fun t => w.up t = a).card + (univ.filter fun t => w.down t = a).card

/-- The number of injective cycles with the colours of `w`, for the assignment `a` of rows to the letters. -/
def cyc (F : Fin L → Perm (Fin n)) (w : Word) (a : Fin w.letters ↪ Fin L) : ℕ :=
  (univ.filter fun q : (Fin w.len ↪ Fin n) × (Fin w.len ↪ Fin n) =>
    ∀ t, F (a (w.up t)) (q.1 t) = q.2 t ∧ F (a (w.down t)) (q.1 (finRotate w.len t)) = q.2 t).card

/-- `X_w(F)`: injective cycles with the colours of `w`, averaged over the assignments of rows. -/
def Xw (w : Word) (F : Fin L → Perm (Fin n)) : ℝ :=
  (∑ a : Fin w.letters ↪ Fin L, (cyc F w a : ℝ)) / Fintype.card (Fin w.letters ↪ Fin L)

end

end LatinSeq
