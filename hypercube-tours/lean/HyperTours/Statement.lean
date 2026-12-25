module

public import Tours.Statement

/-!
# Random link tours of the hypercube: the statements

The vertices of `Q n` are the words of length `n` in two letters. The costs are independent
with common law `ρ`, one for every element of `Sym2 (Cube n)` (only those of the edges of
the cube are ever used). `IsCostLaw`, `IsSolution` and `beta` are those of the library `Tours`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace HyperTours

open Tours

/-- The proof behind the numeral `2` of the definitions below. Giving it a name makes these
definitions the same terms here and in `Challenge.lean`. -/
theorem two_atLeastTwo : Nat.AtLeastTwo (2 : ℕ) := ⟨le_rfl⟩

attribute [local instance] two_atLeastTwo

/-! ## The hypercube -/

/-- The words of length `n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The hypercube: two words are joined when they differ in exactly one letter. -/
def Q (n : ℕ) : SimpleGraph (Cube n) where
  Adj x y := #{i | x i ≠ y i} = 1
  symm := ⟨fun _ _ h => (congrArg Finset.card (Finset.filter_congr fun _ _ => ne_comm)).trans h⟩
  loopless := ⟨fun x h => by
    rw [Finset.filter_false_of_mem fun i _ => not_not_intro (Eq.refl (x i))] at h
    exact Nat.zero_ne_one (Finset.card_empty.symm.trans h)⟩

instance (n : ℕ) : DecidableRel (Q n).Adj := fun x y =>
  inferInstanceAs (Decidable (#{i | x i ≠ y i} = 1))

/-! ## Tours, factors and least costs, on any finite graph -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge set of a Hamiltonian cycle of `G`. -/
def IsTour (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧ M = p.edges.toFinset

/-- A set of edges of `G` with exactly two edges at every vertex. -/
def IsTwoFactor (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ v, #{e ∈ M | v ∈ e} = 2

open Classical in
/-- The least cost of a set of edges satisfying `P` (`0` if there is none). -/
noncomputable def leastCost (P : Finset (Sym2 V) → Prop) (z : Sym2 V → ℝ) : ℝ :=
  if h : ({M | P M} : Finset (Finset (Sym2 V))).Nonempty then
    ({M | P M} : Finset (Finset (Sym2 V))).inf' h fun M => ∑ e ∈ M, z e
  else 0

/-- `T(Q_n)`. -/
noncomputable def tourCost (n : ℕ) (z : Sym2 (Cube n) → ℝ) : ℝ := leastCost (IsTour (Q n)) z

/-- `T_2(Q_n)`. -/
noncomputable def factorCost (n : ℕ) (z : Sym2 (Cube n) → ℝ) : ℝ :=
  leastCost (IsTwoFactor (Q n)) z

/-- Independent costs of law `ρ`. -/
noncomputable def cubeCosts (n : ℕ) (ρ : Measure ℝ) : Measure (Sym2 (Cube n) → ℝ) :=
  Measure.pi fun _ => ρ

/-- `n^{1/s} 2^{-n}`. -/
noncomputable def scale (s : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (1 / s) / 2 ^ n

/-! ## The theorem -/

/-- **Theorem 1, convergence.** `n^{1/s} 2^{-n} T(Q_n) → β_{2,s}` in `L^p`, and the same for
`2`-factors. -/
def HypercubeLimit : Prop :=
  ∀ (s : ℝ) (p : ℝ≥0∞) (ρ μ : Measure ℝ), 0 < s → 1 ≤ p → p ≠ ⊤ → IsCostLaw s ρ →
    MemLp id p ρ → IsSolution 2 s μ → 0 < beta s μ ∧
      Tendsto (fun n : ℕ => eLpNorm (fun z => scale s n * tourCost n z - beta s μ) p
        (cubeCosts n ρ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun z => scale s n * factorCost n z - beta s μ) p
        (cubeCosts n ρ)) atTop (𝓝 0)

/-- The uniform law on `[0, 1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

/-- **Theorem 1, concentration** for exponential costs of mean one and uniform costs. -/
def HypercubeConcentration : Prop :=
  ∀ (ρ μ : Measure ℝ), (ρ = expMeasure 1 ∨ ρ = unif) → IsSolution 2 1 μ →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (cubeCosts n ρ).real {z | ε < |(n : ℝ) / 2 ^ n * tourCost n z - beta 1 μ|}
        ≤ Real.exp (-c * 2 ^ n / n)

end HyperTours
