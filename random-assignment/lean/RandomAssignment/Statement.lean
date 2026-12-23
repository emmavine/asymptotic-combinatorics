module

public import Mathlib

/-!
# Random assignment on regular bipartite graphs: the statement

A bipartite graph on `n + n` vertices is a set `E ⊆ Fin n × Fin n` of pairs
(left vertex, right vertex), so it is simple by construction. The costs are
independent exponential variables of mean one, one for every pair; only those on
`E` are used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace RandomAssignment

variable {n : ℕ}

/-- Every vertex, on both sides, has degree `d`. -/
def IsRegular (d : ℕ) (E : Finset (Fin n × Fin n)) : Prop :=
  (∀ i, #{j | (i, j) ∈ E} = d) ∧ (∀ j, #{i | (i, j) ∈ E} = d)

/-- The perfect matchings of `E`, seen as permutations. -/
def perfectMatchings (E : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  {σ | ∀ i, (i, σ i) ∈ E}

/-- The least cost of a perfect matching of `E` (`0` if there is none). -/
noncomputable def minCost (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) : ℝ :=
  if h : (perfectMatchings E).Nonempty then
    (perfectMatchings E).inf' h fun σ => ∑ i, w (i, σ i)
  else 0

/-- Independent exponential costs of mean one. -/
noncomputable def costLaw (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi fun _ => expMeasure 1

/-- The limit for the complete bipartite graph `K_{n,n}` (Aldous's theorem). It is proved in
`CompleteGraph/Main.lean`. -/
def CompleteGraphLimit : Prop :=
  Tendsto (fun n => ∫ w, minCost (univ : Finset (Fin n × Fin n)) w ∂costLaw n) atTop
    (𝓝 (Real.pi ^ 2 / 6))

/-- The normalised error `d C(G) / n - π² / 6`. -/
noncomputable def err (d : ℕ) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) : ℝ :=
  (d : ℝ) / n * minCost E w - Real.pi ^ 2 / 6

/-- Theorem 1: `d C(G) / n → π² / 6` in every `L^p`, with exponentially small deviation
probabilities, uniformly over all `d`-regular bipartite graphs as `d → ∞`. -/
def MainStatement : Prop :=
  ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∀ ε : ℝ, 0 < ε →
    ∃ d₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (n d : ℕ) (E : Finset (Fin n × Fin n)), d₀ ≤ d → d ≤ n → IsRegular d E →
        eLpNorm (err d E) p (costLaw n) ≤ ENNReal.ofReal ε ∧
        (costLaw n).real {w | ε < |err d E w|} ≤ Real.exp (-c * n)

/-! ## Sanity checks on the statement -/

instance : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure (costLaw n) := by unfold costLaw; infer_instance

/-- The complete bipartite graph is `n`-regular. -/
theorem isRegular_univ : IsRegular n (univ : Finset (Fin n × Fin n)) := by
  constructor <;> intro i <;> simp

/-- A regular graph of positive degree has a perfect matching, so that `minCost` is
not the default value `0`. -/
theorem perfectMatchings_nonempty {d : ℕ} {E : Finset (Fin n × Fin n)} (hd : 0 < d)
    (hE : IsRegular d E) : (perfectMatchings E).Nonempty := by
  let N : Fin n → Finset (Fin n) := fun i => {j | (i, j) ∈ E}
  have hall : ∀ s : Finset (Fin n), #s ≤ #(s.biUnion N) := by
    intro s
    have h1 : ∑ i ∈ s, #(N i) = #s * d := by
      rw [sum_congr rfl fun i _ => hE.1 i, sum_const, smul_eq_mul]
    have h2 : ∑ i ∈ s, #(N i) ≤ ∑ j ∈ s.biUnion N, #{i | (i, j) ∈ E} := by
      have hsub : ∀ i ∈ s, N i = (s.biUnion N).filter fun j => (i, j) ∈ E := by
        intro i hi
        ext j
        simp only [mem_filter, mem_biUnion]
        exact ⟨fun hj => ⟨⟨i, hi, hj⟩, by simpa [N] using hj⟩, fun h => by simpa [N] using h.2⟩
      rw [sum_congr rfl fun i hi => congrArg card (hsub i hi)]
      simp only [card_filter]
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      exact sum_le_sum_of_subset (subset_univ s)
    rw [sum_congr rfl fun j _ => hE.2 j, sum_const, smul_eq_mul, h1] at h2
    exact Nat.le_of_mul_le_mul_right h2 hd
  obtain ⟨f, hf, hfN⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  simp only [perfectMatchings, mem_filter, mem_univ, true_and]
  intro i
  simpa [N] using hfN i

/-- `n = d = 1`: the only perfect matching is the single edge. -/
theorem minCost_one (w : Fin 1 × Fin 1 → ℝ) : minCost univ w = w (0, 0) := by
  have h : perfectMatchings (univ : Finset (Fin 1 × Fin 1)) = {1} := by decide
  unfold minCost
  simp [h]

/-- `n = d = 2`: the cheaper of the two matchings. -/
theorem minCost_two (w : Fin 2 × Fin 2 → ℝ) :
    minCost univ w = min (w (0, 0) + w (1, 1)) (w (0, 1) + w (1, 0)) := by
  have h : perfectMatchings (univ : Finset (Fin 2 × Fin 2)) = {1, Equiv.swap 0 1} := by decide
  unfold minCost
  simp [h, Fin.sum_univ_two]

end RandomAssignment
