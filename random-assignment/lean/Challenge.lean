module

public import Mathlib

/-!
# Random assignment on regular bipartite graphs

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

A simple bipartite graph with `n` vertices on each side is a finite set `E` of pairs (left vertex, right vertex). Its
edges get independent exponential costs of mean one, and `minCost E w` is the least cost of a perfect matching.
Four statements are proved:

* `uniformLimit`: for a `d`-regular graph, `d C(E) / n → π² / 6` as `d → ∞`, in every `L^p`, with exponentially small
  deviation probabilities, uniformly over all such graphs;
* `conjectureOne`: the form of Conjecture 1 of Frieze and Johansson (arXiv:1504.00312), for sequences of graphs;
* `completeGraphFormula`: `E C(K_{n,n}) = 1 + 1/4 + ... + 1/n²`;
* `ringExample`: a ring of blocks `K_{d,d}` minus an edge is `d`-regular and has the same limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace AssignmentStatement

variable {n : ℕ}

/-- A set `E` of pairs (left vertex, right vertex) is a simple bipartite graph on `n + n` vertices. It is `d`-regular
if every vertex, on both sides, has degree `d`. -/
def IsRegular (d : ℕ) (E : Finset (Fin n × Fin n)) : Prop :=
  (∀ i, #{j | (i, j) ∈ E} = d) ∧ (∀ j, #{i | (i, j) ∈ E} = d)

/-- The perfect matchings of `E`, seen as permutations. -/
def perfectMatchings (E : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  {σ | ∀ i, (i, σ i) ∈ E}

/-- The least cost of a perfect matching of `E` for the edge costs `w` (`0` if there is no perfect matching, which does
not happen for a regular graph of positive degree). -/
noncomputable def minCost (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) : ℝ :=
  if h : (perfectMatchings E).Nonempty then
    (perfectMatchings E).inf' h fun σ => ∑ i, w (i, σ i)
  else 0

/-- Independent costs, one for every pair, each with the exponential law of rate one (mean one). Only the costs of the
edges of the graph enter `minCost`. -/
noncomputable def costLaw (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi fun _ => expMeasure 1

/-- `d C(E) / n - π² / 6`. -/
noncomputable def err (d : ℕ) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) : ℝ :=
  (d : ℝ) / n * minCost E w - Real.pi ^ 2 / 6

/-- `d C(E) / n → π² / 6` in every `L^p`, `1 ≤ p < ∞`, with exponentially small deviation probabilities, uniformly over
all `d`-regular bipartite graphs as `d → ∞`. The constants `d₀` and `c` depend on `p` and `ε` only. -/
def UniformLimit : Prop :=
  ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∀ ε : ℝ, 0 < ε →
    ∃ d₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n → IsRegular d E →
        eLpNorm (err d E) p (costLaw n) ≤ ENNReal.ofReal ε ∧
        (costLaw n).real {w | ε < |err d E w|} ≤ Real.exp (-c * n)

/-- Conjecture 1 of Frieze and Johansson (arXiv:1504.00312): along every sequence of `d`-regular bipartite graphs with
`d → ∞`, the expected least cost is `(1 + o(1)) (n / d) π² / 6`. -/
def ConjectureOne : Prop :=
  ∀ (n d : ℕ → ℕ) (E : (m : ℕ) → Finset (Fin (n m) × Fin (n m))),
    Tendsto d atTop atTop → (∀ m, d m ≤ n m) → (∀ m, IsRegular (d m) (E m)) →
    Tendsto (fun m => ∫ w, (d m : ℝ) / n m * minCost (E m) w ∂costLaw (n m)) atTop
      (𝓝 (Real.pi ^ 2 / 6))

/-- The expected least cost for the complete bipartite graph `K_{n,n}` is `1 + 1/4 + ... + 1/n²`. -/
def CompleteGraphFormula : Prop :=
  ∀ n : ℕ, ∫ w, minCost (univ : Finset (Fin n × Fin n)) w ∂costLaw n
    = ∑ k ∈ range n, 1 / ((k : ℝ) + 1) ^ 2

/-- The ring of `k` blocks. The vertex number `r + d b` (`r < d`, `b < k`) of a side is the vertex `r` of the block `b`.
The block `b` is `K_{d,d}` without the edge between its two vertices `0`, and the left vertex `0` of the block `b` is
joined to the right vertex `0` of the block `b + 1 mod k`. -/
def ring (k d : ℕ) : Finset (Fin (k * d) × Fin (k * d)) :=
  {e | ((finProdFinEquiv.symm e.2).1 : ℕ) =
    if ((finProdFinEquiv.symm e.1).2 : ℕ) = 0 ∧ ((finProdFinEquiv.symm e.2).2 : ℕ) = 0
    then (((finProdFinEquiv.symm e.1).1 : ℕ) + 1) % k
    else ((finProdFinEquiv.symm e.1).1 : ℕ)}

/-- The rings are `d`-regular, and their normalised expected cost tends to `π² / 6` as `d → ∞`, uniformly in the number
of blocks. -/
def RingExample : Prop :=
  (∀ k d : ℕ, IsRegular d (ring k d)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ k d : ℕ, 1 ≤ k → d₀ ≤ d →
    |∫ w, (d : ℝ) / (k * d : ℕ) * minCost (ring k d) w ∂costLaw (k * d) - Real.pi ^ 2 / 6| ≤ ε

/-- The uniform limit. -/
theorem uniformLimit : UniformLimit := by
  sorry

/-- Conjecture 1 of Frieze and Johansson. -/
theorem conjectureOne : ConjectureOne := by
  sorry

/-- The exact expectation for the complete bipartite graph. -/
theorem completeGraphFormula : CompleteGraphFormula := by
  sorry

/-- The ring of blocks. -/
theorem ringExample : RingExample := by
  sorry

end AssignmentStatement
