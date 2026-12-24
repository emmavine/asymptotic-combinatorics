module

public import DenseHost.Steps

@[expose] public section

/-!
# Section 5, the plan: `Section5` from named steps

A *place* is a pair `(v, i)` (vertex, half-edge). A labelling `lab` of the places by cells gives the graph `LK G lab` of the
potential links: two places of the same cell on adjacent vertices. `pms G lab` is the set of its perfect matchings. The three
counts of the article are the numbers of perfect matchings without double link for three labellings:
* `C_k`: the cell of `(v, i)` is `i`;
* `k!^N N_k`: one cell only;
* `S_k`: the cell of `(v, i)` is `(i, σ_v i)`, summed over all choices of one permutation `σ_v` at each vertex.
-/

namespace DenseHost.Blocks

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {N k : ℕ} {κ : Type}

/-- The places. -/
abbrev Pl (N k : ℕ) := Fin N × Fin k

/-- Potential links: same cell, adjacent vertices. -/
def LK (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (a b : Pl N k) : Prop := lab a = lab b ∧ G.Adj a.1 b.1

/-- The perfect matchings of the graph of potential links, as involutions of the places. -/
def pms (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) : Finset (Perm (Pl N k)) :=
  univ.filter fun ω => (∀ a, ω (ω a) = a) ∧ ∀ a, LK G lab a (ω a)

/-- No double link: two places of the same vertex are not linked to the same vertex. -/
def Simple (ω : Perm (Pl N k)) : Prop := ∀ a b : Pl N k, a ≠ b → a.1 = b.1 → (ω a).1 ≠ (ω b).1

/-- The cells of the case `S_k`. -/
def labP (σ : Fin N → Perm (Fin k)) (a : Pl N k) : Fin k × Fin k := (a.2, σ a.1 a.2)

/-- The size of the cell of a place. -/
def Ms (lab : Pl N k → κ) (a : Pl N k) : ℕ := (univ.filter fun b => lab b = lab a).card

/-- The number of potential links at a place. -/
def dg' (G : SimpleGraph (Fin N)) (lab : Pl N k → κ) (a : Pl N k) : ℕ := (univ.filter fun b => LK G lab a b).card

/-- `p = g/N`. -/
def pp (n g : ℕ) : ℝ := (g : ℝ) / (2 * n : ℕ)

/-- `N^(δ/10^6)`, the scale of `k`. -/
def Tn (δ : ℝ) (n : ℕ) : ℝ := ((2 * n : ℕ) : ℝ) ^ (δ / 10 ^ 6)

/-- The labelling is typical: large cells, and every place has about `p M` potential links. -/
def TypLab (G : SimpleGraph (Fin N)) (p β : ℝ) (lab : Pl N k → κ) : Prop :=
  ∀ a, (N : ℝ) / (2 * k) ≤ Ms lab a ∧ |(dg' G lab a : ℝ) - p * Ms lab a| ≤ β * (p * Ms lab a)

/-- The expected number of double links, `∑ 1/(p² M M')` over the potential double links. -/
def Lam (G : SimpleGraph (Fin N)) (p : ℝ) (lab : Pl N k → κ) : ℝ :=
  (∑ a : Pl N k, ∑ b : Pl N k, ∑ a' : Pl N k, ∑ b' : Pl N k,
    if a ≠ b ∧ a.1 = b.1 ∧ a' ≠ b' ∧ a'.1 = b'.1 ∧ LK G lab a a' ∧ LK G lab b b' then
      1 / (p ^ 2 * (Ms lab a * Ms lab b)) else 0) / 4

/-- The quantifiers of Section 5. -/
def Unif (P : ℝ → ℝ → ℝ → ∀ n g : ℕ, SimpleGraph (Fin (2 * n)) → ℕ → Prop) : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ)
    (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 2 * Tn δ n → P c₀ δ ε n g G k

/-! ## The steps -/

/-- Number of perfect matchings of the blow-up of the host by `k` (one cell). The error is `ε/N^(δ/10^6)`. -/
def StepOne : Prop := Unif fun _ δ ε n g G k =>
  |((pms (k := k) G fun _ => ()).card : ℝ) / (((2 * n * k - 1).doubleFactorial : ℝ) * pp n g ^ (n * k) *
    Real.exp (1 / 4 + 1 / (4 * pp n g))) - 1| ≤ ε / Tn δ n

/-- The Gaussian estimate for `k²` cells. -/
def StepPerm : Prop := Unif fun _ _ ε n g G k => 3 ≤ k →
  |(∑ σ : Fin (2 * n) → Perm (Fin k), ((pms G (labP σ)).card : ℝ)) / (Ik (2 * n) k * pp n g ^ (n * k) *
    Real.exp (k / (2 * pp n g))) - 1| ≤ ε

/-- The states which are typical for the host: typical cells, and the right value of `Lam`. -/
def TypState (δ : ℝ) (n g : ℕ) (G : SimpleGraph (Fin (2 * n))) (ε : ℝ) (σ : Fin (2 * n) → Perm (Fin k)) : Prop :=
  TypLab G (pp n g) ((Tn δ n ^ 90)⁻¹) (labP σ) ∧ |Lam G (pp n g) (labP σ) - (k : ℝ) ^ 2 / (4 * pp n g)| ≤ ε

/-- The other states have a negligible weight. -/
def StepTyp : Prop := Unif fun _ δ ε n g G k => 3 ≤ k →
  ∑ σ ∈ (univ : Finset (Fin (2 * n) → Perm (Fin k))).filter (fun σ => ¬ TypState δ n g G ε σ),
    ((pms G (labP σ)).card : ℝ) ≤ ε * Real.exp (-((k : ℝ) ^ 2 / (4 * pp n g))) * (Ik (2 * n) k * pp n g ^ (n * k))

/-- The probability that a uniform perfect matching has no double link. -/
def StepSimple : Prop := Unif fun _ δ ε n g G k => ∀ (κ : Type) (lab : Pl (2 * n) k → κ),
  TypLab G (pp n g) ((Tn δ n ^ 90)⁻¹) lab →
    |(((pms G lab).filter Simple).card : ℝ) - Real.exp (-Lam G (pp n g) lab) * (pms G lab).card| ≤
      ε * (Real.exp (-Lam G (pp n g) lab) * (pms G lab).card)

/-- The labellings of the cases `C_k` and `N_k` are typical, with the values of `Lam`. -/
def StepLam : Prop := Unif fun _ δ ε n g G k =>
  (TypLab G (pp n g) ((Tn δ n ^ 90)⁻¹) (fun a : Pl (2 * n) k => a.2) ∧
    |Lam G (pp n g) (fun a : Pl (2 * n) k => a.2) - k * (k - 1) / (4 * pp n g)| ≤ ε) ∧
  (TypLab G (pp n g) ((Tn δ n ^ 90)⁻¹) (fun _ : Pl (2 * n) k => ()) ∧
    |Lam G (pp n g) (fun _ : Pl (2 * n) k => ()) - ((k : ℝ) - 1) ^ 2 / (4 * pp n g)| ≤ ε)

/-- The three bijections, and the product over independent colours. -/
def StepBij : Prop := ∀ (N k : ℕ) (G : SimpleGraph (Fin N)),
  tuples G k = ((pms (k := k) G fun a => a.2).filter Simple).card ∧
  (factors G k).card * k.factorial ^ N = ((pms (k := k) G fun _ => ()).filter Simple).card ∧
  (∑ F ∈ factors G k, Col k F ^ 2 = ∑ σ : Fin N → Perm (Fin k), ((pms G (labP σ)).filter Simple).card) ∧
  (pms (k := k) G fun a => a.2).card = (pms (k := 1) G fun _ => ()).card ^ k

end

end DenseHost.Blocks
