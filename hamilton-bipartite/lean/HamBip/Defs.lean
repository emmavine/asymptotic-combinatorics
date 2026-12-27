module

public import HamBip.Relation
public import LatinSeq.SmallBlock.Moments
public import OneFactorizations.Cumulants.Templates

/-!
# The objects of the proof

Bipartite graphs `Bip n`, regular graphs `regs n j`, `Emu`, `zbar` (`z_j`), `bsize`, the cells: those of `LatinSeq`. New here:

* a colour is an ordered Hamiltonian pair `p : Pr n` of permutations; `edg p` is the union of its two matchings;
* `HP G` (`H(G)` in the article), `hbar n j` (`y_j`), `Ph n m` (the product of `y_2, y_4, …, y_{2m}`), `HC m G` (lists of `m` pairs with
  union `G`), `gf n m G` (`f_{2m}(G)`);
* a prefix `w : Pre n t k`: `t` single matchings (`t = 0` if `n` is even, `t = 1` if `n` is odd) and then `k` pairs; `rm w` is the graph
  which remains; `qU` and `pU` are the laws of the prefix under the random construction and under the uniform law on the lists of
  `L` pairs, `EntU` is the relative entropy;
* two lists with the same union: the matchings of the rows and of the columns of a family of bijections of the cells, signs.
-/

@[expose] public section

namespace HamBip

open Finset Equiv
open LatinSeq (Bip regs Emu zbar Z IsPartial Word cell Ymat pdens bsize)
open LatinSeq.SmallBlock (cells Tup)
open scoped Classical

noncomputable section

variable {n t k m L : ℕ}

/-! ## Pairs of matchings -/

/-- An ordered pair of perfect matchings. -/
abbrev Pr (n : ℕ) := Perm (Fin n) × Perm (Fin n)

/-- The union of the two matchings. -/
def edg (p : Pr n) : Bip n := fun c s => p.1 c = s ∨ p.2 c = s

/-- The Hamiltonian pairs of `K_{n,n}`; there are `n! (n - 1)!` of them. -/
def hp (n : ℕ) : Finset (Pr n) := univ.filter fun p => IsHam p.1 p.2

/-- The Hamiltonian pairs of `G`. -/
def hpIn (G : Bip n) : Finset (Pr n) := (hp n).filter fun p => ∀ c s, edg p c s → G c s

/-- The number of Hamiltonian pairs of `G`: twice the number of its Hamilton cycles. -/
def HP (G : Bip n) : ℕ := (hpIn G).card

/-- `y_j = E_{μ_j} HP`. -/
def hbar (n j : ℕ) : ℝ := Emu n j fun G => (HP G : ℝ)

/-- `y_2 y_4 ⋯ y_{2m}`. -/
def Ph (n m : ℕ) : ℝ := ∏ i ∈ Icc 1 m, hbar n (2 * i)

/-- Pairs which are Hamiltonian and pairwise without common edge. -/
def Good (P : Fin m → Pr n) : Prop :=
  (∀ i, P i ∈ hp n) ∧ ∀ i j, i ≠ j → ∀ c s, ¬(edg (P i) c s ∧ edg (P j) c s)

/-- The union of the pairs whose index is in `S`. -/
def uni (P : Fin m → Pr n) (S : Finset (Fin m)) : Bip n := fun c s => ∃ i ∈ S, edg (P i) c s

/-- The number of ordered lists of `m` disjoint Hamiltonian pairs with union `G`. -/
def HC (m : ℕ) (G : Bip n) : ℕ := (univ.filter fun P : Fin m → Pr n => Good P ∧ ∀ c s, G c s ↔ ∃ i, edg (P i) c s).card

/-- `f_{2m}(G) = HC m G / (y_2 y_4 ⋯ y_{2m})`. -/
def gf (n m : ℕ) (G : Bip n) : ℝ := (HC m G : ℝ) / Ph n m

/-! ## Prefixes, the two laws, the entropy -/

/-- `t` matchings, then `k` pairs of matchings. -/
abbrev Pre (n t k : ℕ) := (Fin t → Perm (Fin n)) × (Fin k → Pr n)

/-- All the matchings are disjoint and all the pairs are Hamiltonian. -/
def Adm (w : Pre n t k) : Prop := IsPartial w.1 ∧ Good w.2 ∧ ∀ i j c, ¬edg (w.2 j) c (w.1 i c)

/-- The graph which remains. -/
def rm (w : Pre n t k) : Bip n := fun c s => (∀ i, w.1 i c ≠ s) ∧ ∀ i, ¬edg (w.2 i) c s

/-- The single matchings and the first `i` pairs. -/
def cut (w : Pre n t k) (i : Fin k) : Pre n t i := (w.1, fun a => w.2 (Fin.castLE i.isLt.le a))

/-- The complete lists: for `t + 2 L = n` they are the Latin squares whose given pairs of rows are Hamiltonian. -/
def full (n t L : ℕ) : Finset (Pre n t L) := univ.filter Adm

/-- The average over the complete lists. -/
def avgH (n t L : ℕ) (g : Pre n t L → ℝ) : ℝ := (∑ F ∈ full n t L, g F) / (full n t L).card

/-- The average over the unions of `m` pairs of the list. -/
def avgSubH (m : ℕ) (P : Fin L → Pr n) (g : Bip n → ℝ) : ℝ :=
  (∑ S ∈ powersetCard m (univ : Finset (Fin L)), g (uni P S)) / (powersetCard m (univ : Finset (Fin L))).card

/-- The law of the random construction: uniform matchings, then a uniform Hamiltonian pair of the remaining graph at every step.
The missing mass is the probability that the construction stops. -/
def qU (w : Pre n t k) : ℝ :=
  if Adm w then ((n.factorial : ℝ) ^ t)⁻¹ * ∏ i : Fin k, (HP (rm (cut w i)) : ℝ)⁻¹ else 0

/-- The law of the first `k` pairs of a uniformly random complete list with `L` pairs. -/
def pU (L : ℕ) (w : Pre n t k) : ℝ := if Adm w then (HC (L - k) (rm w) : ℝ) / (full n t L).card else 0

/-- The expectation of a function of the first `k` pairs under the uniform law. -/
def EU (L : ℕ) (g : Pre n t k → ℝ) : ℝ := ∑ w, pU L w * g w

/-- The relative entropy of the first `k` pairs. -/
def EntU (n t L k : ℕ) : ℝ := ∑ w : Pre n t k, pU L w * Real.log (pU L w / qU w)

/-- The number of pairs of the last block: `2 bh ≥ bsize + 2`. -/
def bh (n : ℕ) : ℕ := (bsize n + 1) / 2 + 1

/-- The entropy of all but the last `bh n` pairs, for the parity of `n`. -/
def Hn (n : ℕ) : ℝ := EntU n (n % 2) (n / 2) (n / 2 - bh n)

/-- `z_n^{n mod 2} y_2 y_4 ⋯`. -/
def Pn (n : ℕ) : ℝ := (n.factorial : ℝ) ^ (n % 2) * Ph n (n / 2)

/-- The number of complete lists. -/
def Dn (n : ℕ) : ℕ := (full n (n % 2) (n / 2)).card

/-! ## Coloured cycles -/

/-- Every letter occurs at least twice; consecutive letters may be equal. -/
def AdmW (w : Word) : Prop :=
  2 ≤ w.len ∧ ∀ a, 2 ≤ (univ.filter fun i => w.up i = a).card + (univ.filter fun i => w.down i = a).card

/-- The number of injective cycles `x_0 y_0 x_1 y_1 …` with the colours of `w`, when the pair `a l` is given to the letter `l`. -/
def cycH (P : Fin L → Pr n) (w : Word) (a : Fin w.letters ↪ Fin L) : ℕ :=
  (univ.filter fun q : (Fin w.len ↪ Fin n) × (Fin w.len ↪ Fin n) =>
    ∀ i, edg (P (a (w.up i))) (q.1 i) (q.2 i) ∧ edg (P (a (w.down i))) (q.1 (finRotate w.len i)) (q.2 i)).card

/-- The mean of this number over the assignments of pairs to the letters. -/
def XwH (w : Word) (P : Fin L → Pr n) : ℝ :=
  (∑ a : Fin w.letters ↪ Fin L, (cycH P w a : ℝ)) / Fintype.card (Fin w.letters ↪ Fin L)

/-! ## The polynomial -/

/-- `W_G(t)`: the mean of `∏ (1 + t Y_e)` over the edges of a uniformly random Hamiltonian pair of `K_{n,n}`. -/
def WH {n : ℕ} (G : Bip n) (p : ℝ) : Polynomial ℝ :=
  Polynomial.C (((hp n).card : ℝ)⁻¹) * ∑ q ∈ hp n, ∏ c,
    ((1 + Polynomial.C (Ymat G p c (q.1 c)) * Polynomial.X) * (1 + Polynomial.C (Ymat G p c (q.2 c)) * Polynomial.X))

/-- The Taylor polynomial of degree `L` of `log W_G`, evaluated at `1`. -/
def TaylorH (L n j : ℕ) (G : Bip n) : ℝ :=
  ∑ i ∈ Icc 1 L, iteratedDeriv i (fun t : ℝ => Real.log ((WH G (pdens n j)).eval t)) 0 / i.factorial

/-! ## Two lists with the same union: cells -/

/-- `π`: for each column the permutation of the `k` indices; `ρ`: for each symbol. The cells have the same sizes. -/
def Compat (π ρ : Fin n → Perm (Fin k)) : Prop := ∀ i j, (cell π i j).card = (cell ρ i j).card

/-- The matching with the index `i` in the first list (a row). -/
def rowM {π ρ : Fin n → Perm (Fin k)} (g : Tup (cells π) (cells ρ)) (i : Fin k) : Perm (Fin n) where
  toFun u := (g (toLex (i, π u i)) ⟨u, LatinSeq.SmallBlock.mem_cells.2 rfl⟩).1
  invFun v := ((g (toLex (i, ρ v i))).symm ⟨v, LatinSeq.SmallBlock.mem_cells.2 rfl⟩).1
  left_inv u := by
    set y := g (toLex (i, π u i)) ⟨u, LatinSeq.SmallBlock.mem_cells.2 rfl⟩ with hy
    have h : ρ y.1 i = π u i := LatinSeq.SmallBlock.mem_cells.1 y.2
    have key : ∀ (j : Fin k) (e : ρ y.1 i = j) (z : {x // x ∈ cells π (toLex (i, j))}), g (toLex (i, j)) z = ⟨y.1, LatinSeq.SmallBlock.mem_cells.2 e⟩ →
        ((g (toLex (i, ρ y.1 i))).symm ⟨y.1, LatinSeq.SmallBlock.mem_cells.2 rfl⟩).1 = z.1 := by
      intro j e z hz
      subst e
      rw [← hz, Equiv.symm_apply_apply]
    exact key _ h ⟨u, _⟩ rfl
  right_inv v := by
    set x := (g (toLex (i, ρ v i))).symm ⟨v, LatinSeq.SmallBlock.mem_cells.2 rfl⟩ with hx
    have h : π x.1 i = ρ v i := LatinSeq.SmallBlock.mem_cells.1 x.2
    have key : ∀ (j : Fin k) (e : π x.1 i = j) (z : {x // x ∈ cells ρ (toLex (i, j))}), (g (toLex (i, j))).symm z = ⟨x.1, LatinSeq.SmallBlock.mem_cells.2 e⟩ →
        (g (toLex (i, π x.1 i)) ⟨x.1, LatinSeq.SmallBlock.mem_cells.2 rfl⟩).1 = z.1 := by
      intro j e z hz
      subst e
      rw [← hz, Equiv.apply_symm_apply]
    exact key _ h ⟨v, _⟩ rfl

/-- The matching with the index `j` in the second list (a column). -/
def colM {π ρ : Fin n → Perm (Fin k)} (g : Tup (cells π) (cells ρ)) (j : Fin k) : Perm (Fin n) where
  toFun u := (g (toLex ((π u).symm j, j)) ⟨u, LatinSeq.SmallBlock.mem_cells.2 ((π u).apply_symm_apply j)⟩).1
  invFun v := ((g (toLex ((ρ v).symm j, j))).symm ⟨v, LatinSeq.SmallBlock.mem_cells.2 ((ρ v).apply_symm_apply j)⟩).1
  left_inv u := by
    set y := g (toLex ((π u).symm j, j)) ⟨u, LatinSeq.SmallBlock.mem_cells.2 ((π u).apply_symm_apply j)⟩ with hy
    have h : (ρ y.1).symm j = (π u).symm j := by rw [Equiv.symm_apply_eq]; exact (LatinSeq.SmallBlock.mem_cells.1 y.2).symm
    have key : ∀ (i : Fin k) (e : (ρ y.1).symm j = i) (hh : y.1 ∈ cells ρ (toLex (i, j))) (z : {x // x ∈ cells π (toLex (i, j))}),
        g (toLex (i, j)) z = ⟨y.1, hh⟩ →
        ((g (toLex ((ρ y.1).symm j, j))).symm ⟨y.1, LatinSeq.SmallBlock.mem_cells.2 ((ρ y.1).apply_symm_apply j)⟩).1 = z.1 := by
      intro i e hh z hz
      subst e
      rw [← hz, Equiv.symm_apply_apply]
    exact key _ h y.2 ⟨u, _⟩ rfl
  right_inv v := by
    set x := (g (toLex ((ρ v).symm j, j))).symm ⟨v, LatinSeq.SmallBlock.mem_cells.2 ((ρ v).apply_symm_apply j)⟩ with hx
    have h : (π x.1).symm j = (ρ v).symm j := by rw [Equiv.symm_apply_eq]; exact (LatinSeq.SmallBlock.mem_cells.1 x.2).symm
    have key : ∀ (i : Fin k) (e : (π x.1).symm j = i) (hh : x.1 ∈ cells π (toLex (i, j))) (z : {x // x ∈ cells ρ (toLex (i, j))}),
        (g (toLex (i, j))).symm z = ⟨x.1, hh⟩ →
        (g (toLex ((π x.1).symm j, j)) ⟨x.1, LatinSeq.SmallBlock.mem_cells.2 ((π x.1).apply_symm_apply j)⟩).1 = z.1 := by
      intro i e hh z hz
      subst e
      rw [← hz, Equiv.apply_symm_apply]
    exact key _ h x.2 ⟨v, _⟩ rfl

/-- The two indices of the pair `a`. -/
def ix (a : Fin m) (ε : Fin 2) : Fin (2 * m) := ⟨2 * a + ε, by have := a.isLt; have := ε.isLt; omega⟩

/-- The pair `a` of rows, of columns, is Hamiltonian. -/
def RowH {π ρ : Fin n → Perm (Fin (2 * m))} (a : Fin m) (g : Tup (cells π) (cells ρ)) : Prop :=
  IsHam (rowM g (ix a 0)) (rowM g (ix a 1))
def ColH {π ρ : Fin n → Perm (Fin (2 * m))} (a : Fin m) (g : Tup (cells π) (cells ρ)) : Prop :=
  IsHam (colM g (ix a 0)) (colM g (ix a 1))

/-- The proportion of the families of bijections with the property `Q`. -/
def cellP (π ρ : Fin n → Perm (Fin k)) (Q : Tup (cells π) (cells ρ) → Prop) : ℝ :=
  ((univ.filter Q).card : ℝ) / Fintype.card (Tup (cells π) (cells ρ))

/-- The sign of a pair of families of permutations. -/
def sg (π ρ : Fin n → Perm (Fin k)) : ℤ := (∏ u, (Perm.sign (π u) : ℤ)) * ∏ v, (Perm.sign (ρ v) : ℤ)

end

end HamBip
