module

public import Mathlib
public import BlockLaws.Main

/-!
# Universality of block counts in Latin squares

All probabilities are finite sums over three independent uniform assignments.
The reference colour on each axis is `none`. For a colour set of size i+1,
the indices in `Fin i` denote the other colours. An event of the complete
table is allowed to be any predicate on that table.
-/

@[expose] public section

namespace LatinBlocks

open Finset Matrix

noncomputable section

variable {n D i j k : ℕ}

/-! ## Random partitions and Latin squares -/

abbrev Colour (i : ℕ) := Option (Fin i)
abbrev Sizes (i : ℕ) := Colour i → ℕ
abbrev Paint (n i : ℕ) := Fin n → Colour i
abbrev Mark (D : ℕ) := Fin D → ℤ
abbrev Array3 (n D : ℕ) := Fin n → Fin n → Fin n → Mark D
abbrev Pair (D i j : ℕ) := Fin D × Fin i × Fin j
abbrev Block (D i j k : ℕ) := Pair D i j × Fin k
abbrev Full (D i j k : ℕ) := Fin D × Colour i × Colour j × Colour k

/-- A finite real expectation. -/
def avg {α : Type} [Fintype α] (p f : α → ℝ) : ℝ :=
  ∑ x, p x * f x

def mass {α : Type} [Fintype α] (p : α → ℝ) (S : α → Prop) : ℝ := by
  classical
  exact ∑ x, if S x then p x else 0

def IsLaw {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def prob (n : ℕ) (s : Sizes i) (a : Colour i) : ℝ := (s a : ℝ) / n

abbrev Square (n : ℕ) := Fin n → Fin n → Fin n

/-- The two bijectivity conditions for a Latin square. -/
def Latin (L : Square n) : Prop :=
  (∀ x, Function.Bijective (L x)) ∧ (∀ y, Function.Bijective fun x => L x y)

def incidence (L : Square n) : Array3 n 1 :=
  fun x y z _ => if L x y = z then 1 else 0

def countColour (X : Paint n i) (a : Colour i) : ℕ :=
  (univ.filter (fun x => X x = a)).card

def Fits (s : Sizes i) (X : Paint n i) : Prop := countColour X = s

instance decidableFits (s : Sizes i) : DecidablePred (Fits (n := n) s) := fun X => by
  unfold Fits
  infer_instance

/-- All assignments with these labelled class sizes. -/
def assignments (n : ℕ) (s : Sizes i) : Finset (Paint n i) := univ.filter (Fits s)

/-- One coordinate of the full table is the signed sum of marks in that block. -/
def table (A : Array3 n D) (X : Paint n i) (Y : Paint n j) (Z : Paint n k)
    (b : Full D i j k) : ℤ :=
  ∑ x, ∑ y, ∑ z, if X x = b.2.1 ∧ Y y = b.2.2.1 ∧ Z z = b.2.2.2 then A x y z b.1 else 0

def inject (b : Block D i j k) : Full D i j k :=
  (b.1.1, some b.1.2.1, some b.1.2.2, some b.2)

def free (A : Array3 n D) (X : Paint n i) (Y : Paint n j) (Z : Paint n k)
    (b : Block D i j k) : ℤ :=
  table A X Y Z (inject b)

def uniform (n : ℕ) (s : Sizes i) (X : Paint n i) : ℝ :=
  if Fits s X then 1 / ((assignments n s).card : ℝ) else 0

/-- The three colourings are uniform and independent. -/
def draw (n : ℕ) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : Paint n i → Paint n j → Paint n k → Prop) : ℝ :=
  avg (uniform n s) (fun X => avg (uniform n t) (fun Y => mass (uniform n u) (E X Y)))

def law (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop) : ℝ :=
  draw n s t u (fun X Y Z => E (table A X Y Z))

def point (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (v : Block D i j k → ℤ) : ℝ :=
  draw n s t u (fun X Y Z => free A X Y Z = v)

/-- Powers 4 and 7 are h and H. The relative error is a constant times scale^(-21). -/
def scale (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 160 : ℝ)

/-- The number of colours is i + 1 and every class has proportion at least n^(-1/40). -/
def Valid (n : ℕ) (s : Sizes i) : Prop :=
  1 ≤ i ∧ (∑ a, s a) = n ∧ ∀ a, 1 ≤ scale n ^ 4 * prob n s a

def SameLawBound (A A' : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (δ : ℝ) : Prop :=
  ∀ E, |law A s t u E - law A' s t u E| ≤ δ

def Lines (A : Array3 n D) (l : Mark D) : Prop :=
  (∀ y z d, ∑ x, A x y z d = l d) ∧
  (∀ x z d, ∑ y, A x y z d = l d) ∧
  (∀ x y d, ∑ z, A x y z d = l d)

/-- The uniform estimate for the complete table on arbitrary admissible partitions. -/
def LatinBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {i j k : ℕ}
    (s : Sizes i) (t : Sizes j) (u : Sizes k), Valid n s → Valid n t → Valid n u →
    ∀ L L' : Square n, Latin L → Latin L' →
      SameLawBound (incidence L) (incidence L') s t u (C / (n:ℝ) ^ (21/160:ℝ))

/-- The equal-size theorem, with q = i+1, including q = 1. -/
def EqualBlocks : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ i m : ℕ, n = (i+1)*m →
    (i+1)^40 ≤ n → ∀ L L' : Square n, Latin L → Latin L' →
      SameLawBound (incidence L) (incidence L')
        (fun _ : Colour i => m) (fun _ : Colour i => m) (fun _ : Colour i => m)
        (C / (n:ℝ) ^ (21/160:ℝ))

/-- Theorem 1.1 with at least two classes per axis. -/
theorem latin_bound : LatinBound :=
  BlockLaws.latin_bound

theorem equal_blocks : EqualBlocks :=
  BlockLaws.equal_blocks

/-- The case of a one-class axis in Theorem 1.1, for general constant line sums. -/
theorem degenerate {A B : Array3 n D} {l : Mark D} (hA : Lines A l) (hB : Lines B l)
    (s : Sizes i) (t : Sizes j) (u : Sizes k) (h : i = 0 ∨ j = 0 ∨ k = 0) :
    law A s t u = law B s t u :=
  BlockLaws.degenerate hA hB s t u h

/-! ## Local probabilities and arithmetic support -/

def cov (p : Colour i → ℝ) (a b : Fin i) : ℝ :=
  (if a = b then p (some a) else 0) - p (some a) * p (some b)

def weight (v : Mark D) : ℝ := ∑ d, |(v d : ℝ)|

def Bounded (A : Array3 n D) (L : ℝ) : Prop :=
  (∀ y z, ∑ x, weight (A x y z) ≤ L) ∧
  (∀ x z, ∑ y, weight (A x y z) ≤ L) ∧
  (∀ x y, ∑ z, weight (A x y z) ≤ L)

def gram (A : Array3 n D) (d e : Fin D) : ℝ :=
  (∑ x, ∑ y, ∑ z, (A x y z d : ℝ) * A x y z e) / (n : ℝ)^2

def pairCov (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (u v : Pair D i j) : ℝ :=
  gram A u.1 v.1 * cov p u.2.1 v.2.1 * cov q u.2.2 v.2.2

/-- Number of positions carrying a given mark. -/
def occurrences (A : Array3 n D) (v : Mark D) : ℕ :=
  ∑ x, ∑ y, ∑ z, if A x y z = v then 1 else 0

def covariance (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (r : Colour k → ℝ) : Matrix (Block D i j k) (Block D i j k) ℝ :=
  Matrix.of (fun a b => pairCov A p q a.1 b.1 * cov r a.2 b.2)

def mean (n : ℕ) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (b : Block D i j k) : ℝ :=
  (l b.1.1 : ℝ) * (n : ℝ)^2 * prob n s (some b.1.2.1) *
    prob n t (some b.1.2.2) * prob n u (some b.2)

def deltaVec (n : ℕ) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) (b : Block D i j k) : ℝ :=
  ((x b : ℝ) - mean n l s t u b) / n

def V (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k) :=
  covariance A (prob n s) (prob n t) (prob n u)

def radiusSq (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) : ℝ :=
  let z := deltaVec n l s t u x
  z ⬝ᵥ (V A s t u)⁻¹.mulVec z

/-- A Gaussian density evaluated on a grid with spacing 1/n. -/
def reference (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) : ℝ :=
  Real.exp (-radiusSq A l s t u x / 2) /
    (((n : ℝ) * Real.sqrt (2 * Real.pi)) ^ Fintype.card (Block D i j k) *
      Real.sqrt (V A s t u).det)

abbrev Output (D i j k : ℕ) := Block D i j k → ℤ
abbrev Cell (i j k : ℕ) := Fin i × Fin j × Fin k

def slot (d : Fin D) (b : Cell i j k) : Block D i j k := ((d,b.1,b.2.1),b.2.2)

def marks (x : Output D i j k) (b : Cell i j k) : Mark D := fun d => x (slot d b)

def frequent (A : Array3 n D) (δ : ℝ) : Set (Mark D) :=
  {v | δ*(n:ℝ)^2 ≤ occurrences A v}

def lattice (A : Array3 n D) (δ : ℝ) : Submodule ℤ (Mark D) :=
  Submodule.span ℤ (frequent A δ)

/-- The frequent marks span a full-rank lattice containing all marks. -/
def FullRank (A : Array3 n D) (δ : ℝ) : Prop :=
  Module.finrank ℤ (lattice A δ) = D ∧ ∀ x y z, A x y z ∈ lattice A δ

def onLattice (A : Array3 n D) (δ : ℝ) (x : Output D i j k) : Prop :=
  ∀ c, marks x c ∈ lattice A δ

def index (A : Array3 n D) (δ : ℝ) := (lattice A δ).toAddSubgroup.index

/-- The index of the intersection in the first lattice. -/
def relative (A B : Array3 n D) (δ : ℝ) :=
  (lattice B δ).toAddSubgroup.relIndex (lattice A δ).toAddSubgroup

def density (A : Array3 n D) (δ : ℝ) (l : Mark D)
    (s : Sizes i) (t : Sizes j) (u : Sizes k) (x : Output D i j k) :=
  (index A δ : ℝ)^(i*j*k) * reference A l s t u x

/-- Local estimates on the lattice of frequent marks, in physical coordinates. -/
def IntrinsicLocal : Prop :=
  ∀ (D Λ : ℕ), 0 < D → 1 ≤ Λ → ∀ δ ρ : ℝ, 0 < δ → 0 < ρ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∀ (A : Array3 n D) (l : Mark D), Bounded A Λ → Lines A l → FullRank A δ →
        (0 < (V A s t u).det) ∧ (0 < index A δ) ∧
        (∀ x, ¬ onLattice A δ x → point A s t u x = 0) ∧
        (∀ x, onLattice A δ x → radiusSq A l s t u x ≤ (scale n ^ 7)^2 →
          0 < point A s t u x ∧
          |point A s t u x - density A δ l s t u x| ≤
            C / scale n ^ 21 * density A δ l s t u x) ∧
        draw n s t u (fun X Y Z =>
          (ρ * scale n ^ 7)^2 < radiusSq A l s t u (free A X Y Z)) ≤
            C * Real.exp (-(c * scale n ^ 14))

/-- Positive definiteness in physical coordinates at every admissible order. -/
theorem positive_definite {Λ : ℕ} {δ : ℝ} {A : Array3 n D} {l : Mark D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k} (hn : 0 < n) (hD : 0 < D)
    (hδ : 0 < δ) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (ha : Bounded A Λ) (hl : Lines A l) (hg : FullRank A δ) :
    (V A s t u).PosDef := by
  obtain ⟨L,hL,hU⟩ := BlockLaws.Comparison.Lattice.Intrinsic.uniform_presentation D Λ
  obtain ⟨F,_,T,e,rfl,rfl,hb,_,hgen⟩ := hU A l hn hδ ha hl hg
  obtain ⟨K,_,hK⟩ := BlockLaws.Covariance.bounds D hD L δ hL hδ
  have hp := (hK n hn T (BlockLaws.prob n s) (BlockLaws.prob n t) (BlockLaws.prob n u)
    (BlockLaws.scale n ^ 4) (one_le_pow₀ (BlockLaws.scale_ge hn))
    hb hgen (BlockLaws.Valid.law hs hn) (BlockLaws.Valid.law ht hn)
    (BlockLaws.Valid.law hu hn) hs.2.2 ht.2.2 hu.2.2).block_pos
  change (BlockLaws.V (F.frame.array T) s t u).PosDef
  rw [BlockLaws.Comparison.Lattice.Intrinsic.congruence]
  have htr : BlockLaws.Comparison.Lattice.Intrinsic.expand (i := i) (j := j) (k := k)
      F.frame.basisᵀ =
      (BlockLaws.Comparison.Lattice.Intrinsic.expand F.frame.basis)ᴴ := by
    ext x y
    change (if BlockLaws.Comparison.Lattice.cell x = BlockLaws.Comparison.Lattice.cell y
        then F.frame.basis y.1.1 x.1.1 else 0) = star (if
        BlockLaws.Comparison.Lattice.cell y = BlockLaws.Comparison.Lattice.cell x
        then F.frame.basis y.1.1 x.1.1 else 0)
    simp only [eq_comm, star_trivial]
  rw [htr]
  apply hp.mul_mul_conjTranspose_same
  apply Matrix.vecMul_injective_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det,BlockLaws.Comparison.Lattice.Intrinsic.expand_det]
  exact F.frame.unit.pow _

/-- Theorem 2.1, including positive central masses and the exponential tail. -/
theorem lattice_local : IntrinsicLocal :=
  BlockLaws.lattice_local

/-! ## Overlap and total variation -/

abbrev Outcome (n i j k : ℕ) := Paint n i × Paint n j × Paint n k

def observe (A : Array3 n D) (w : Outcome n i j k) : Block D i j k → ℤ :=
  free A w.1 w.2.1 w.2.2

def support (A : Array3 n D) (i j k : ℕ) : Finset (Output D i j k) :=
  univ.image (observe (i := i) (j := j) (k := k) A)

/-- Sum of pointwise minima. On arrays with the same line sums it also
    equals the overlap on the complete tables. -/
def overlap (A B : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k) : ℝ :=
  ∑ x ∈ support A i j k ∪ support B i j k, min (point A s t u x) (point B s t u x)

def factor (m r i j k : ℕ) : ℝ := 1 / (max m r : ℝ) ^ (i*j*k)

/-- Uniform relative error for two arrays whose own frequent marks determine
    the lattices. The common Gram matrix is in the physical coordinates. -/
def IntrinsicOverlap : Prop :=
  ∀ (D Λ : ℕ), 0 < D → 1 ≤ Λ → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∀ (A B : Array3 n D) (l : Mark D),
      Bounded A Λ → Lines A l → FullRank A δ →
      Bounded B Λ → Lines B l → FullRank B δ → gram A = gram B →
      |overlap A B s t u - factor (relative A B δ) (relative B A δ) i j k| ≤
        C / scale n ^ 21 * factor (relative A B δ) (relative B A δ) i j k

/-- Uniformity for two arrays on the same full-rank lattice, even if it is
    a proper sublattice of the ambient integer lattice. -/
def IntrinsicUniversal : Prop :=
  ∀ (D Λ : ℕ), 0 < D → 1 ≤ Λ → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∀ (A B : Array3 n D) (l : Mark D),
      Bounded A Λ → Lines A l → FullRank A δ →
      Bounded B Λ → Lines B l → FullRank B δ → gram A = gram B →
      lattice A δ = lattice B δ → SameLawBound A B s t u (C / scale n ^ 21)

/-- Relative overlap in Theorem 2.2. -/
theorem comparison : IntrinsicOverlap :=
  BlockLaws.comparison

theorem same_lattice : IntrinsicUniversal :=
  BlockLaws.same_lattice

/-- The overlap determines total variation for events of the complete table. -/
theorem variation {A B : Array3 n D} {l : Mark D} {s : Sizes i} {t : Sizes j} {u : Sizes k}
    (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (ha : Lines A l) (hb : Lines B l) :
    SameLawBound A B s t u (1-overlap A B s t u) ∧
    ∃ E, law A s t u E - law B s t u E = 1-overlap A B s t u :=
  BlockLaws.variation hn hs ht hu ha hb

/-- Expectation with respect to the three independent uniform colorings of
the prescribed profiles. -/
def expect (n : ℕ) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (f : Paint n i → Paint n j → Paint n k → ℝ) : ℝ :=
  avg (uniform n s) (fun X => avg (uniform n t) (fun Y => avg (uniform n u) (f X Y)))

/-- The covariance matrix of the centered and scaled free coordinates. -/
def exactCov (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (a b : Block D i j k) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - 1)) ^ 3 *
    (gram A a.1.1 b.1.1 - (l a.1.1 : ℝ) * (l b.1.1 : ℝ) / n) *
    cov (prob n s) a.1.2.1 b.1.2.1 * cov (prob n t) a.1.2.2 b.1.2.2 *
    cov (prob n u) a.2 b.2

/-- The mean in Proposition 2.3, also for order one. -/
theorem mean_free {A : Array3 n D} {l : Mark D} {s : Sizes i} {t : Sizes j} {u : Sizes k}
    (hn : 0 < n) (hs : (∑ a, s a) = n)
    (ht : (∑ a, t a) = n) (hu : (∑ a, u a) = n) (h : Lines A l)
    (a : Block D i j k) :
    expect n s t u (fun X Y Z => (free A X Y Z a : ℝ)) = mean n l s t u a :=
  BlockLaws.Exact.mean_free_of_totals hn hs ht hu h a

/-- The finite covariance in Proposition 2.3 for every pair of free coordinates. -/
theorem covariance_delta {A : Array3 n D} {l : Mark D} {s : Sizes i} {t : Sizes j} {u : Sizes k}
    (hn : 1 < n) (hs : (∑ a, s a) = n)
    (ht : (∑ a, t a) = n) (hu : (∑ a, u a) = n) (h : Lines A l)
    (a b : Block D i j k) :
    expect n s t u (fun X Y Z => deltaVec n l s t u (free A X Y Z) a *
      deltaVec n l s t u (free A X Y Z) b) = exactCov A l s t u a b :=
  BlockLaws.Exact.covariance_delta_of_totals hn hs ht hu h a b

/-! ## Perfect balance and exact counting -/

/-- A simple strength-two orthogonal array with three columns and index r,
represented by its incidence function. -/
def Simple (A : Array3 n 1) (r : ℕ) : Prop :=
  Lines A (fun _ => (r:ℤ)) ∧ ∀ x y z, A x y z 0 = 0 ∨ A x y z 0 = 1

/-- All complete tables from this class agree in total variation up to the stated error. -/
def SimpleBound : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∀ A B : Array3 n 1, Simple A r → Simple B r →
        SameLawBound A B s t u (C / scale n ^ 21)

/-- Here i+1 is the number of classes on each axis. -/
def mainTerm (n i r : ℕ) : ℝ :=
  Real.sqrt (((i:ℝ)+1) ^ (3*(i+1)*i^2)) /
    ((n:ℝ) * Real.sqrt (2 * Real.pi * r)) ^ (i^3)

/-- Every block of the complete table has the same count. -/
def probability (A : Array3 n 1) (i m x : ℕ) : ℝ :=
  law A (fun _ : Colour i => m) (fun _ : Colour i => m)
    (fun _ : Colour i => m) (fun T => ∀ b, T b = (x:ℤ))

/-- The arithmetic condition is written as an equality fixing the common count x. -/
def Balanced : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ i m x : ℕ, 1 ≤ i → n = (i+1)*m → (i+1)^40 ≤ n → r*n^2 = (i+1)^3*x →
      ∀ A : Array3 n 1, Simple A r →
        0 < probability A i m x ∧
        |probability A i m x - mainTerm n i r| ≤ C / scale n ^ 21 * mainTerm n i r

/-- Writing the Latin square estimate with the exact finite population normalization. -/
def correctedTerm (n i : ℕ) : ℝ :=
  mainTerm n i 1 * (1 - 1/(n:ℝ)) ^ (i^3)

def LatinBalanced : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
    ∀ i m x : ℕ, 1 ≤ i → n = (i+1)*m → (i+1)^40 ≤ n → n^2 = (i+1)^3*x →
      ∀ L : Square n, Latin L →
        0 < probability (incidence L) i m x ∧
        |probability (incidence L) i m x - correctedTerm n i| ≤
          C / scale n ^ 21 * correctedTerm n i

/-- Half-size subsets on all three axes for orders divisible by four. -/
def Halves : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : ℕ, n = 4*w → ∀ L : Square n, Latin L →
      let P := probability (incidence L) 1 (2*w) (2*w^2)
      let M := 8 / ((n:ℝ) * Real.sqrt (2 * Real.pi))
      0 < P ∧ |P-M| ≤ C / scale n ^ 21 * M

/-- Multinomial factor, allowing empty colour classes. -/
def multinomial (n : ℕ) (s : Sizes i) : ℝ :=
  (n.factorial : ℝ) / ∏ a, ((s a).factorial : ℝ)

/-- The three profiles are prescribed separately. The event sees the full table. -/
def triples (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop) : Finset (Paint n i × Paint n j × Paint n k) := by
  classical
  exact (assignments n s ×ˢ (assignments n t ×ˢ assignments n u)).filter
    (fun p => E (table A p.1 p.2.1 p.2.2))

def ProfileCount : Prop :=
  ∀ {i n : ℕ} {s : Sizes i}, (∑ a, s a) = n →
    ((assignments n s).card : ℝ) = multinomial n s

def TripleCount : Prop :=
  ∀ {n D i j k : ℕ} (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop),
    (∑ a, s a) = n → (∑ b, t b) = n → (∑ c, u c) = n →
      ((triples A s t u E).card : ℝ) = law A s t u E * (multinomial n s * multinomial n t * multinomial n u)

def BalancedCount : Prop :=
  ∀ {n D : ℕ} (A : Array3 n D) {i m : ℕ}, n = (i + 1) * m → ∀ x : ℤ,
    let s := fun _ : Colour i => m
    ((triples A s s s (fun T => ∀ b, T b = x)).card : ℝ) =
      law A s s s (fun T => ∀ b, T b = x) *
        ((n.factorial : ℝ) / (m.factorial : ℝ) ^ (i + 1)) ^ 3

/-- The factor counts triples of labelled partitions of the three axes. -/
def choices (n i m : ℕ) : ℝ :=
  ((n.factorial:ℝ) / (m.factorial:ℝ) ^ (i+1)) ^ 3

def number (A : Array3 n 1) (i m x : ℕ) : ℕ :=
  (triples A (fun _ : Colour i => m) (fun _ : Colour i => m)
    (fun _ : Colour i => m) (fun T => ∀ b, T b = (x:ℤ))).card

def EnumerationBound : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ i m x : ℕ, 1 ≤ i → n = (i+1)*m → (i+1)^40 ≤ n → r*n^2 = (i+1)^3*x →
      ∀ A : Array3 n 1, Simple A r →
        let M := mainTerm n i r * choices n i m
        0 < number A i m x ∧ |(number A i m x:ℝ) - M| ≤ C / scale n ^ 21 * M

def axis (p : Colour i → ℝ) : Matrix (Fin i) (Fin i) ℝ := Matrix.of (cov p)

/-- Corollary 3.1 with fixed index. -/
theorem simple_bound : SimpleBound :=
  BlockLaws.Balance.simple_bound

theorem balanced : Balanced :=
  BlockLaws.Balance.balanced

/-- Theorem 1.2 with the finite population correction. -/
theorem latin_balanced : LatinBalanced :=
  BlockLaws.Balance.latin_balanced

theorem halves : Halves :=
  BlockLaws.Balance.halves

theorem enumeration : EnumerationBound :=
  BlockLaws.Balance.enumeration

theorem number_eq (A : Array3 n 1) {m : ℕ} (he : n = (i+1)*m) (x : ℕ) :
    (number A i m x : ℝ) = probability A i m x * choices n i m :=
  BlockLaws.Balance.number_eq A he x

theorem det_axis (p : Colour i → ℝ) (hp : IsLaw p) :
    (axis p).det = ∏ a, p a :=
  BlockLaws.Balance.det_axis p hp

theorem assignments_card : ProfileCount :=
  @BlockLaws.Enumeration.assignments_card

theorem triples_card : TripleCount :=
  @BlockLaws.Enumeration.triples_card

theorem balanced_card : BalancedCount :=
  @BlockLaws.Enumeration.balanced_card

theorem simple_exists [NeZero n] {r : ℕ} (hr : r ≤ n) : ∃ A : Array3 n 1, Simple A r :=
  BlockLaws.Balance.simple_exists hr

theorem witnesses (i N : ℕ) (hi : 1 ≤ i) :
    ∃ n ≥ N, ∃ m x : ℕ, n = (i+1)*m ∧ (i+1)^40 ≤ n ∧ n^2 = (i+1)^3*x ∧
      ∃ L : Square n, Latin L ∧ 0 < probability (incidence L) i m x :=
  BlockLaws.Balance.witnesses i N hi

/-! ## Equal means and covariances on different lattices -/

/-- The arithmetic obstruction with nonnegative counts, for all large orders. -/
def Obstruction : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∃ A B : Array3 n 1,
    (∀ x y z d, 0 ≤ A x y z d ∧ 0 ≤ B x y z d) ∧
    Lines A (fun _ => 6) ∧ Lines B (fun _ => 6) ∧
    gram A = (fun _ _ => 12) ∧ gram B = (fun _ _ => 12) ∧
    ∀ {i j k : ℕ} (s : Sizes i) (t : Sizes j) (u : Sizes k),
      Valid n s → Valid n t → Valid n u →
      ∃ v : ℝ, SameLawBound A B s t u v ∧
        (∃ E, law A s t u E - law B s t u E = v) ∧
        |(1-v) - 1 / (2:ℝ)^(i*j*k)| ≤
          C / scale n ^ 21 * (1 / (2:ℝ)^(i*j*k))

theorem obstruction : Obstruction :=
  BlockLaws.Parity.obstruction

/-! ## Families under shared partitions -/

abbrev Family (n D : ℕ) := Fin D → Square n

def LatinFamily (S : Family n D) : Prop := ∀ d, Latin (S d)

def agreeing (S : Family n D) (d e : Fin D) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => S d p.1 p.2 = S e p.1 p.2)

/-- A private cell has a symbol unique to this square at this cell. -/
def proper (S : Family n D) (d : Fin D) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => ∀ e, d ≠ e → S d p.1 p.2 ≠ S e p.1 p.2)

def Orthogonal (A B : Square n) : Prop :=
  Function.Bijective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2))

def MOLS (S : Family n D) : Prop :=
  LatinFamily S ∧ ∀ d e, d ≠ e → Orthogonal (S d) (S e)

/-- Count the cells meeting the three colour restrictions in square b.1. -/
def blocks (S : Family n D) (X : Paint n i) (Y : Paint n j) (Z : Paint n k)
    (b : Full D i j k) : ℤ :=
  ∑ x, ∑ y, if X x = b.2.1 ∧ Y y = b.2.2.1 ∧ Z (S b.1 x y) = b.2.2.2 then 1 else 0

/-- An array with a single mark arising as a Latin incidence array. -/
def Encoded (A : Array3 n 1) : Prop :=
  ∃ L : Square n, Latin L ∧ A = incidence L

def agreement (S : Family n D) (d e : Fin D) : ℝ :=
  ((agreeing S d e).card : ℝ) / (n : ℝ)^2

def Private (S : Family n D) (δ : ℝ) : Prop :=
  ∀ d, δ * (n : ℝ)^2 ≤ (proper S d).card

def jointLaw (S : Family n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (E : (Full D i j k → ℤ) → Prop) : ℝ :=
  draw n s t u (fun X Y Z => E (blocks S X Y Z))

def JointBound (S T : Family n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (ε : ℝ) : Prop :=
  ∀ E, |jointLaw S s t u E - jointLaw T s t u E| ≤ ε

/-- Families with the same agreement matrix and many private cells. -/
def FamilyLaw : Prop :=
  ∀ (D : ℕ), 0 < D → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {i j k : ℕ}
      (s : Sizes i) (t : Sizes j) (u : Sizes k), Valid n s → Valid n t → Valid n u →
      ∀ S T : Family n D, LatinFamily S → LatinFamily T → Private S δ → Private T δ →
        agreement S = agreement T → JointBound S T s t u (C / scale n ^ 21)

/-- The only family parameter in this comparison is its size. -/
def MolsLaw : Prop :=
  ∀ (D : ℕ), 0 < D →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {i j k : ℕ}
      (s : Sizes i) (t : Sizes j) (u : Sizes k), Valid n s → Valid n t → Valid n u →
      ∀ S T : Family n D, MOLS S → MOLS T → JointBound S T s t u (C / scale n ^ 21)

/-- Allows the two Latin encodings to come from different constructions. -/
def EncodedLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ {i j k : ℕ}
    (s : Sizes i) (t : Sizes j) (u : Sizes k), Valid n s → Valid n t → Valid n u →
    ∀ A B : Array3 n 1, Encoded A → Encoded B → SameLawBound A B s t u (C / scale n ^ 21)

/-- Corollary 3.2, with a uniform lower bound on the fraction of private cells. -/
theorem families : FamilyLaw :=
  BlockLaws.families

theorem orthogonal : MolsLaw := by
  intro D hD
  obtain ⟨C,hC,N,hN,h⟩ := BlockLaws.orthogonal D hD
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn i j k s t u hs ht hu S T hS hT
  exact h n hn s t u hs ht hu S T ⟨hS.1,hS.2⟩ ⟨hT.1,hT.2⟩

/-! ## Four Latin encodings -/

abbrev Ternary (n : ℕ) := Fin n → Fin n → Fin n → Prop

def indicator (R : Ternary n) : Array3 n 1 := by
  classical
  exact fun x y z _ => if R x y z then 1 else 0

theorem encodings : EncodedLaw :=
  BlockLaws.encodings

theorem orthogonal_array (f g h : Fin (n^2) → Fin n)
    (hxy : Function.Bijective (fun a => (f a, g a)))
    (hxz : Function.Bijective (fun a => (f a, h a)))
    (hyz : Function.Bijective (fun a => (g a, h a))) :
    Encoded (n := n) (fun x y z _ =>
      ∑ a, if f a = x ∧ g a = y ∧ h a = z then 1 else 0) :=
  BlockLaws.Examples.OrthogonalArray.encoded ⟨f,g,h,hxy,hxz,hyz⟩

theorem steiner (S : Finset (Finset (Fin n))) (hs : ∀ B ∈ S, B.card = 3)
    (hp : ∀ x y, x ≠ y → ∃! B, B ∈ S ∧ x ∈ B ∧ y ∈ B) :
    Encoded (indicator (fun x y z : Fin n => (x = y ∧ y = z) ∨ {x,y,z} ∈ S)) :=
  BlockLaws.Examples.SteinerTripleSystem.encoded ⟨S,hs,hp⟩

theorem one_factorization (F : Fin n → Option (Fin n) → Option (Fin n) → Prop)
    (hs : ∀ c v w, F c v w → F c w v) (hl : ∀ c v, ¬ F c v v)
    (hm : ∀ c v, ∃! w, F c v w) (hp : ∀ v w, v ≠ w → ∃! c, F c v w) :
    Encoded (indicator (fun x y c : Fin n => F c (some x) (if x = y then none else some y))) :=
  BlockLaws.Examples.OneFactorization.encoded ⟨F,hs,hl,hm,hp⟩

theorem plane_section {m : ℕ} (F : (Fin m → Fin n) → Fin n)
    (h : ∀ (a : Fin m) (p : Fin m → Fin n), Function.Bijective
      (fun x => F (Function.update p a x)))
    (a b : Fin m) (hab : a ≠ b) (p : Fin m → Fin n) :
    Encoded (n := n) (incidence (fun x y => F (Function.update (Function.update p a x) b y))) :=
  BlockLaws.Examples.LatinHypercube.encoded (F := F) h hab p

/-! ## Congruences on the free counts -/

open Filter
open scoped Topology

namespace Boxes

def Interior (n : ℕ) (η : ℝ) (s : Sizes i) : Prop :=
  (∑ c, s c) = n ∧ ∀ c, η ≤ prob n s c

def peak (ℓ : Block 1 i j k → ℕ) : ℕ := univ.sup ℓ

def volume (ℓ : Block 1 i j k → ℕ) : ℕ := ∏ b, ℓ b

/-- All the specified congruences are imposed simultaneously. -/
def residue (Q : Square n) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (ℓ : Block 1 i j k → ℕ) (a : Block 1 i j k → ℤ) : ℝ :=
  draw n s t u (fun X Y Z => ∀ b,
    a b ≡ free (incidence Q) X Y Z b [ZMOD (ℓ b : ℤ)])

/-- Quantitative relative error for moduli bounded by a fixed small
    multiple of the order. The dimensions and the proportion bound are fixed. -/
def BoxEstimate : Prop :=
  ∀ (i j k : ℕ), 0 < i → 0 < j → 0 < k → ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      ∀ (Q : Square n) (s : Sizes i) (t : Sizes j) (u : Sizes k), Latin Q →
      Interior n η s → Interior n η t → Interior n η u →
      ∀ (ℓ : Block 1 i j k → ℕ), (∀ b, 1 ≤ ℓ b) → C * (peak ℓ : ℝ) ≤ n →
      ∀ a, |(volume ℓ : ℝ) * residue Q s t u ℓ a - 1| ≤
        C * ((peak ℓ : ℝ) / n + 1 / scale n ^ 21)

/-- Uniform joint residues on the free blocks, with one modulus per block. -/
def Critical : Prop :=
  ∀ (i j k : ℕ), 0 < i → 0 < j → 0 < k → ∀ η : ℝ, 0 < η →
    ∀ (n : ℕ → ℕ) (ℓ : ℕ → Block 1 i j k → ℕ), Tendsto n atTop atTop →
    ∀ (Q : (m : ℕ) → Square (n m)) (s : ℕ → Sizes i) (t : ℕ → Sizes j) (u : ℕ → Sizes k),
      (∀ᶠ m in atTop, Latin (Q m) ∧ Interior (n m) η (s m) ∧
        Interior (n m) η (t m) ∧ Interior (n m) η (u m) ∧ (∀ b, 2 ≤ ℓ m b)) →
      ((∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ a,
        |(volume (ℓ m) : ℝ) * residue (Q m) (s m) (t m) (u m) (ℓ m) a - 1| ≤ ε) ↔
        Tendsto (fun m => (peak (ℓ m) : ℝ) / (n m : ℝ)) atTop (𝓝 0))

end Boxes

/-- Theorem 10.1 in fixed dimension. -/
theorem residue_boxes : Boxes.BoxEstimate :=
  BlockLaws.residue_boxes

theorem joint_threshold : Boxes.Critical :=
  BlockLaws.joint_threshold

namespace Residues
open Real

/-- The chosen class and its complement both have proportion at least η. -/
def Interior (n : ℕ) (η : ℝ) (s : Sizes 1) : Prop :=
  (∑ c, s c) = n ∧ ∀ c, η ≤ prob n s c

/-- Count cells whose row, column and symbol are all selected. -/
def count (Q : Square n) (X Y Z : Paint n 1) : ℤ :=
  ∑ x, ∑ y, if X x = some 0 ∧ Y y = some 0 ∧ Z (Q x y) = some 0 then 1 else 0

/-- The probability of residue a for modulus l. -/
def residue (Q : Square n) (s t u : Sizes 1) (l : ℕ) (a : ℤ) : ℝ :=
  draw n s t u (fun X Y Z => a ≡ count Q X Y Z [ZMOD (l:ℤ)])

def centre (n : ℕ) (s t u : Sizes 1) : ℝ :=
  (n:ℝ)^2 * prob n s (some 0) * prob n t (some 0) * prob n u (some 0)

def axisVariance (n : ℕ) (s : Sizes 1) : ℝ :=
  prob n s (some 0) * (1 - prob n s (some 0))

def variance (n : ℕ) (s t u : Sizes 1) : ℝ :=
  axisVariance n s * axisVariance n t * axisVariance n u

/-- Finite population correction for the Fourier profile. -/
def corrected (n : ℕ) (s t u : Sizes 1) : ℝ :=
  ((n:ℝ) / ((n:ℝ) - 1))^2 * variance n s t u

/-- The real form of the periodic Gaussian Fourier series. -/
def profile (n : ℕ) (s t u : Sizes 1) (l : ℕ) (a : ℤ) : ℝ :=
  ∑' j : ℤ, exp (-2 * π^2 * corrected n s t u * (n:ℝ)^2 * (j:ℝ)^2 / (l:ℝ)^2) *
    cos (2 * π * (j:ℝ) * (centre n s t u - a) / (l:ℝ))

/-- Uniform relative error over every residue is equivalent to a modulus
small compared with the order. The sequence of orders need not contain
every integer. -/
def CriticalModulus : Prop :=
  ∀ η : ℝ, 0 < η → ∀ (n l : ℕ → ℕ), Tendsto n atTop atTop →
    ∀ (Q : (m : ℕ) → Square (n m)) (s t u : ℕ → Sizes 1),
    (∀ᶠ m in atTop, Latin (Q m) ∧ Interior (n m) η (s m) ∧
      Interior (n m) η (t m) ∧ Interior (n m) η (u m) ∧ 2 ≤ l m) →
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ a : ℤ,
        |(l m : ℝ) * residue (Q m) (s m) (t m) (u m) (l m) a - 1| ≤ ε) ↔
      Tendsto (fun m => (l m : ℝ) / (n m : ℝ)) atTop (𝓝 0))

/-- Uniform approximation through the transition region, including all
smaller moduli. No convergence of any proportions or of l/n is required. -/
def Transition : Prop :=
  ∀ η B ε : ℝ, 0 < η → 0 < B → 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
    ∀ (Q : Square n) (s t u : Sizes 1), Latin Q →
      Interior n η s → Interior n η t → Interior n η u →
      ∀ l : ℕ, 2 ≤ l → (l:ℝ) ≤ B*n → ∀ a : ℤ,
        |(l:ℝ) * residue Q s t u l a - profile n s t u l a| ≤ ε

/-- The selected residue is allowed to be any integer representative. -/
def Quantitative : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
    ∀ (Q : Square n) (s t u : Sizes 1), Latin Q →
      Interior n η s → Interior n η t → Interior n η u →
      ∀ l : ℕ, 2 ≤ l →
        (∀ a : ℤ, |(l:ℝ) * residue Q s t u l a - profile n s t u l a| ≤
          K * (1 + ((l:ℝ) / n)^2) / scale n ^ 21) ∧
        (∀ a : ℤ, |profile n s t u l a - 1| ≤ K * ((l:ℝ) / n)^2) ∧
        1 + exp (-(2 * π^2 / ((l:ℝ) / n)^2)) - K / scale n ^ 21 ≤
          (l:ℝ) * residue Q s t u l ⌊centre n s t u⌋

end Residues

/-- Proposition 10.2, with a separate lower bound at the floor of the mean. -/
theorem residue_profile : Residues.Quantitative :=
  BlockLaws.residue_profile

theorem residue_transition : Residues.Transition :=
  BlockLaws.residue_transition

theorem residue_threshold : Residues.CriticalModulus :=
  BlockLaws.residue_threshold

end
end LatinBlocks
