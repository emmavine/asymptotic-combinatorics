module

public import BoundedDegree.Statement

@[expose] public section

/-!
# Degrees of mixed sizes: the statements

`TheoremMain` (Theorem A of the article): the formula `R = Φ exp((1/N) ∑ u(d_i) + o(1))` holds if at most two degrees exceed `Δ` (with any values), or if the degrees
exceeding `Δ`, one of them set aside (of any value), have a sum at most `2 N^(1/150)`.
`CorollaryCMain`, `CorollaryCMainSharp` (Corollary C of the article): `R ~ Φ` for these lists when `r = o(N)`.
`TheoremC` is an intermediate form (sum at most `N^(1/150)`), used in the proof.
-/

namespace MixedDegree

open Finset Filter Topology BoundedDegree

/-- **Theorem A** of the article, statement. Condition (ii) of the article (the degrees larger than `Δ`, the largest
one excepted, add up to at most `2 N^(1/150)`) is written with a set `L` of at most one colour. -/
def TheoremMain : Prop :=
  ∀ Δ : ℕ, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d →
    ((univ.filter fun i => Δ < d i).card ≤ 2 ∨
      ∃ L : Finset (Fin r), L.card ≤ 1 ∧
        ((∑ i ∈ (univ.filter fun i => Δ < d i) \ L, d i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 150) + (N : ℝ) ^ ((1 : ℝ) / 150)) →
      |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε

/-- Condition (i) or (ii) of the main theorem of the article. `sum - sup` is the sum without the largest term. -/
def Covered (N Δ : ℕ) {r : ℕ} (d : Fin r → ℕ) : Prop :=
  (univ.filter fun i => Δ < d i).card ≤ 2 ∨
    ((((∑ i ∈ univ.filter fun i => Δ < d i, d i) - (univ.filter fun i => Δ < d i).sup d : ℕ)) : ℝ)
      ≤ (N : ℝ) ^ ((1 : ℝ) / 150) + (N : ℝ) ^ ((1 : ℝ) / 150)

/-- **Corollary C** of the article, first part. -/
def CorollaryCMain : Prop :=
  ∀ Δ : ℕ, ∀ eps : ℕ → ℝ, Tendsto eps atTop (𝓝 0) → ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → (r : ℝ) ≤ eps N * N → Covered N Δ d →
      |(numFact N d : ℝ) / Phi N d - 1| ≤ ε

/-- **Corollary C**, "the hypothesis is sharp". -/
def CorollaryCMainSharp : Prop :=
  ∀ Δ : ℕ, ∀ (N r : ℕ → ℕ) (d : (n : ℕ) → Fin (r n) → ℕ), Tendsto N atTop atTop → (∀ n, Admissible (N n) (d n)) →
    (∀ n, Covered (N n) Δ (d n)) →
    (Tendsto (fun n => (numFact (N n) (d n) : ℝ) / Phi (N n) (d n)) atTop (𝓝 1) ↔
      Tendsto (fun n => (r n : ℝ) / N n) atTop (𝓝 0))

/-- The intermediate form, for one value of `Δ`. -/
def TheoremCAt (Δ : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d →
    ∀ L : Finset (Fin r), L.card ≤ 1 →
      (((∑ i ∈ (univ.filter fun i => Δ < d i) \ L, d i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 150)) →
        |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε

/-- The intermediate form, for every `Δ`. -/
def TheoremC : Prop := ∀ Δ : ℕ, TheoremCAt Δ

/-- It contains Theorem A. -/
theorem theoremA_of_theoremC (h : TheoremC) : TheoremA := by
  intro Δ ε hε
  obtain ⟨N₀, h⟩ := h Δ ε hε
  refine ⟨N₀, fun N hN r d hd hle => h N hN r d hd ∅ (by simp) ?_⟩
  have e : (univ.filter fun i => Δ < d i) = ∅ :=
    filter_eq_empty_iff.2 fun i _ => not_lt.2 (hle i)
  rw [e, empty_sdiff, sum_empty, Nat.cast_zero]
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

end MixedDegree
