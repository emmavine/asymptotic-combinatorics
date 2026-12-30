module

public import Mathlib

@[expose] public section

/-!
# Counting perfect rainbow matchings in one-factorizations

Theorem 1.1 gives the uniform limit and the first correction.
Theorem 6.1 gives an expansion to any fixed order and a bound on
the formal logarithm coefficients. The three proofs are omitted.
-/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The diagonal carries an extra symbol, unused on the edges. -/
abbrev Coloring (n : ℕ) := Fin n → Fin n → Fin n

variable {n : ℕ}

/-- Deleting the diagonal gives a one-factorization with the other n−1 colours. -/
structure Factorization (s : Fin n) (χ : Coloring n) : Prop where
  symm : ∀ a b, χ a b = χ b a
  diag : ∀ a, χ a a = s
  row : ∀ a, Function.Bijective (χ a)

/-- An edge in increasing order together with its assigned colour. -/
abbrev Tile (n : ℕ) := Fin n × Fin n × Fin n

def ends (e : Tile n) : Finset (Fin n) := {e.1, e.2.1}

def compatible (e f : Tile n) : Prop :=
  Disjoint (ends e) (ends f) ∧ e.2.2 ≠ f.2.2

/-- All packings before enforcing the actual colours. -/
def packings (s : Fin n) (j : ℕ) : Finset (Finset (Tile n)) :=
  (univ.powersetCard j).filter fun F =>
    (∀ e ∈ F, e.1 < e.2.1 ∧ e.2.2 ≠ s) ∧ (F : Set (Tile n)).Pairwise compatible

/-- Each perfect rainbow matching gives one such set, with no ordering of its edges. -/
def rainbowCount (s : Fin n) (χ : Coloring n) (m : ℕ) : ℕ :=
  ((packings s m).filter fun F => ∀ e ∈ F, χ e.1 e.2.1 = e.2.2).card

/-- The cycle is a,b,v,u. Each unordered cycle has eight rooted traversals. -/
def cycles (χ : Coloring n) : ℝ :=
  (∑ a, ∑ b, ∑ u, ∑ v,
    if a ≠ b ∧ u ≠ v ∧ a ≠ u ∧ b ≠ v ∧ a ≠ v ∧ b ≠ u ∧
        χ a b = χ u v ∧ χ a u = χ b v then (1 : ℝ) else 0) / 8

/-- Number of unrestricted perfect matchings times the probability of distinct colours. -/
def reference (n m : ℕ) : ℝ :=
  n.factorial / ((m.factorial : ℝ) * 2^m) *
    ((n-1).descFactorial m / ((n:ℝ)-1)^m)

def ratio (s : Fin n) (χ : Coloring n) (m : ℕ) : ℝ :=
  rainbowCount s χ m / reference n m

/-- Uniform asymptotic formula over all one-factorizations. -/
def Leading : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m →
    ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      |ratio s χ m - Real.exp (-1/4)| ≤ ε

/-- Uniform first correction, with an absolute error constant. -/
def Corrected : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m →
    ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      |ratio s χ m - Real.exp (-1/4) *
        (1 + (-1/3 + cycles χ / (n:ℝ)^3) / n)| ≤ C / (n:ℝ)^2

/-- A centred weight. Diagonal vertex pairs and the extra colour have weight zero. -/
def t (s : Fin n) (χ : Coloring n) (a b c : Fin n) : ℝ :=
  if a = b ∨ c = s then 0 else
    ((if χ a b = c then (1:ℝ) else 0) - 1 / ((n:ℝ)-1)) / n

def wt (s : Fin n) (χ : Coloring n) (e : Tile n) : ℝ := t s χ e.1 e.2.1 e.2.2

def b (s : Fin n) (χ : Coloring n) (j : ℕ) : ℝ :=
  ∑ F ∈ packings s j, ∏ e ∈ F, wt s χ e

/-- The generating series of the signed packing sums through the matching size. -/
def packingSeries {n : ℕ} (s : Fin n) (χ : Coloring n) : PowerSeries ℝ :=
  PowerSeries.mk fun j => if j ≤ n/2 then b s χ j else 0

/-- Coefficients of the formal logarithm. -/
def logWeight {n : ℕ} (s : Fin n) (χ : Coloring n) (i : ℕ) : ℝ :=
  PowerSeries.coeff i (PowerSeries.logOf (packingSeries s χ))

/-- The multiplier series at a nonnegative integer argument. -/
def multiplierSeries (j : ℕ) : PowerSeries ℝ :=
  ∏ i ∈ range j, (1 - PowerSeries.X) *
    (1 - PowerSeries.C (2*(i:ℝ)+1) * PowerSeries.X)⁻¹ *
    (1 - PowerSeries.C ((i:ℝ)+1) * PowerSeries.X)⁻¹

/-- A single family of polynomials, simultaneous in the order and the argument. -/
def Multipliers (P : ℕ → Polynomial ℝ) : Prop :=
  ∀ r, (P r).natDegree ≤ 2*r ∧ ∀ j : ℕ,
    (P r).eval (j:ℝ) = PowerSeries.coeff r (multiplierSeries j)

/-- The Euler differential operator. -/
def euler (f : ℝ → ℝ) (u : ℝ) : ℝ := u * deriv f u

/-- Apply the polynomial in the Euler operator and evaluate at one. -/
def eulerValue (p : Polynomial ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ r ∈ range (p.natDegree+1), p.coeff r * (euler^[r]) f 1

/-- The exponential uses only logarithmic coefficients from 2 through 4h+2. -/
def profile (h : ℕ) (w : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (∑ i ∈ range (4*h+1), w (i+2) * u^(i+2))

def expansion (P : ℕ → Polynomial ℝ) (h n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ r ∈ range (h+1), eulerValue (P r) (profile h w) / (n:ℝ)^r

/-- The constants may depend on h and are chosen before n and the factorization.
For i ≥ 2, natural division (i+1)/4 gives the ceiling of the real quotient (i-2)/4. -/
def AllOrders : Prop :=
  ∃ P : ℕ → Polynomial ℝ, Multipliers P ∧
  ∀ h : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m →
    ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      (∀ i : ℕ, 2 ≤ i → i ≤ 4*h+2 →
        |logWeight s χ i| ≤ C / (n:ℝ)^((i+1)/4)) ∧
      |ratio s χ m - expansion P h n (logWeight s χ)| ≤ C / (n:ℝ)^(h+1)

/-- The uniform leading term follows already from the first recurrence. -/
theorem leading : Leading := by
  sorry

/-- The first correction counts alternating cycles on four distinct vertices. -/
theorem corrected : Corrected := by
  sorry

/-- The development is uniform over all one-factorizations once h is fixed.
The same polynomials work at every precision. -/
theorem all_orders : AllOrders := by
  sorry

end

end RainbowMatchings
