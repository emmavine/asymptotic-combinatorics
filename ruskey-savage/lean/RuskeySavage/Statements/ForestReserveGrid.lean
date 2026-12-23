module

public import RuskeySavage.Statements.Selection

@[expose] public section

/-!
# Statements: reserve, ranks, grid, extreme ranks

* `StepReserve`: the reserve theorem.
* `RankData`: the forest, the reserve and the ranks, before the rounding to a grid.
* `StepRanks`: existence of these data.
* `StepGrid`: the grid theorem.
* `StepExtremes`: the lemma on extreme ranks, which gives (D4).

`Selection/Data.lean` deduces `StepDrawData`, the existence of selection data, from them.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-- `x*`: the prescribed partner if `x` is on a pair that is not saturated, `x` otherwise. -/
def IsStar (M : Finset (Sym2 (V n))) (Sat : Finset (V n)) (x x' : V n) : Prop :=
  if x ∈ holes M ∪ Sat then x' = x else s(x, x') ∈ M

/-- Contribution of `x` to `ν`: `1` if `x` is on a pair that is not saturated. -/
def nuAt (M : Finset (Sym2 (V n))) (Sat : Finset (V n)) (x : V n) : ℝ :=
  if x ∈ holes M ∪ Sat then 0 else 1

/-- Conclusion of the reserve theorem: `P ≤ X` carried by the free edges, `deg X = b`, `deg P ≥ c ρ²` and
`P_{vw} ≤ C ρ d_v d_w`. -/
structure ReserveOK (M : Finset (Sym2 (V n))) (ρ : ℝ) (P X : Sym2 (V n) → ℝ) : Prop where
  P_weight : IsWeight (freeE M) P
  X_weight : IsWeight (freeE M) X
  le : ∀ e, P e ≤ X e
  deg_eq : ∀ v, wdeg X v = bdem M v
  low : ∀ v, 1 / 10 ^ 4 / 6 * ρ ^ 2 ≤ wdeg P v
  quot : QuotLe P (2 * 10 ^ 9 * ρ)

/-- Output of the reserve and of the ordering: `f` to be rounded, reserve `G₀ + B`, vertices `Sat` of the saturated
pairs,
ranks `k`. `r = deg G₀ + deg B`. The bounds come from the degrees of the squares and of the ranks, and from `B ≤ τ P`,
`P_{uv} ≤ C ρ d_u d_v`, `r ≥ τ d`, `ρ = τ²`. -/
structure RankData (c C : ℝ) (M : Finset (Sym2 (V n))) (f G₀ B : Sym2 (V n) → ℝ)
    (Sat : Finset (V n)) (k : V n → ℝ) : Prop where
  f_weight : IsWeight (freeE M) f
  G_weight : IsWeight (freeE M) G₀
  B_weight : IsWeight (freeE M) B
  f_forest : IsAcyc (wsupp f)
  total : ∀ v, wdeg f v + (wdeg G₀ v + wdeg B v) = bdem M v
  G_low : ∀ e ∈ freeE M, c / (n : ℝ) ^ 2 ≤ G₀ e
  G_high : ∀ e, G₀ e ≤ C / n
  r_low : ∀ v, c * tauP n ^ 5 ≤ wdeg G₀ v + wdeg B v
  B_quot : ∀ u v, B s(u, v) ≤
    C * tauP n * ((wdeg G₀ u + wdeg B u) * (wdeg G₀ v + wdeg B v))
  Sat_covered : ∀ v ∈ Sat, v ∉ holes M
  Sat_pair : ∀ u v, s(u, v) ∈ M → u ∈ Sat → v ∈ Sat
  f_sat : ∀ v ∈ Sat, wdeg f v ≤ tauP n
  f_hole : ∀ v ∈ holes M, wdeg f v ≤ 1 + tauP n
  r_sat : ∀ v, v ∈ holes M ∪ Sat → 1 - tauP n ≤ wdeg G₀ v + wdeg B v
  /-- The proposition on the ranks (i) -/
  rank_free : ∀ u v, s(u, v) ∈ freeE M → IsEvenV u → ¬ IsEvenV v →
    k v ≤ k u ∧ (f s(u, v) ≠ 0 → k v = k u)
  /-- The proposition on the ranks (ii) -/
  rank_pair : ∀ u v, s(u, v) ∈ M → IsEvenV u → ¬ IsEvenV v → u ∉ Sat → k v + 1 ≤ k u
  /-- The proposition on the ranks (iii) -/
  rank_B : ∀ u v u' v', B s(u, v) ≠ 0 → IsEvenV u → ¬ IsEvenV v → IsStar M Sat u u' →
    IsStar M Sat v v' → k u' + (nuAt M Sat u + nuAt M Sat v) ≤ k v'

/-- **The reserve theorem**, with its explicit constants and thresholds: `n ≥ 3`, `n^{-1/3} ≤ ρ ≤ 1/2`,
`c = 10^{-4}/6`, `C = 2·10^9`. -/
def StepReserve : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (M : Finset (Sym2 (V n))) (ρ : ℝ), IsMaximalMatchingOf (Q n) M →
    (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ ρ → ρ ≤ 1 / 2 → ∃ P X : Sym2 (V n) → ℝ, ReserveOK M ρ P X

/-- **The ordering of the vertices**, from a reserve `P ≤ X` given by the reserve theorem for
`ρ = τ²`. -/
def StepOptimum : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Finset (Sym2 (V n)))
    (o : Option (Fin n)) (P X : Sym2 (V n) → ℝ), IsMaximalMatchingOf (Q n) M → InCase M o →
      ReserveOK M (tauP n ^ 2) P X →
      ∃ (f G₀ B : Sym2 (V n) → ℝ) (Sat : Finset (V n)) (k : V n → ℝ), RankData c C M f G₀ B Sat k

/-- **The reserve and the ordering** together. Follows from
`StepReserve` and `StepOptimum` (`stepRanks_of`). -/
def StepRanks : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Finset (Sym2 (V n)))
    (o : Option (Fin n)), IsMaximalMatchingOf (Q n) M → InCase M o →
      ∃ (f G₀ B : Sym2 (V n) → ℝ) (Sat : Finset (V n)) (k : V n → ℝ), RankData c C M f G₀ B Sat k

/-- **The grid theorem.** `A` bounds the parameters: `ε ≥ n^{-A}`, `K ≤ n^A`. The output floor is
`B' = 6B + 4A + 11`, and the sequence `η` depends on `a, A, B` only. -/
def StepGrid : Prop :=
  ∀ a A B : ℝ, 0 < a → a < 1 → 0 < A → 0 < B → ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (ε : ℝ) (K : ℕ), 0 < ε → ε < 1 / 10 → (n : ℝ) ^ (-A) ≤ ε →
    (∃ m : ℕ, K = 2 ^ m) → 4 ≤ K → (K : ℝ) ≤ (n : ℝ) ^ A →
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (f Y : Sym2 (V n) → ℝ) (S : Finset (V n)),
      IsMaximalMatchingOf (Q n) M → InCase M o → IsWeight (freeE M) f → IsWeight (freeE M) Y →
      IsAcyc (wsupp f) → (∀ v, wdeg f v + wdeg Y v = bdem M v) → (∀ v, 2 * ε ≤ wdeg Y v) →
      (∀ e ∈ freeE M, (n : ℝ) ^ (-B) ≤ Y e) → QuotLe Y ((n : ℝ) ^ (-a)) →
      (∀ v ∈ holes M, wdeg f v ≤ (1 - ε) * (1 + 1 / K)) →
      (∀ v ∈ S, v ∉ holes M ∧ wdeg f v ≤ (1 - ε) * (1 / K)) →
      ∃ x W : Sym2 (V n) → ℝ, IsWeight (freeE M) x ∧ wsupp x ⊆ wsupp f ∧
        (∀ e, ∃ j : ℕ, x e = j * (1 / (K : ℝ))) ∧ (∀ v ∈ S, wdeg x v ≤ 1 / K) ∧
        (∀ v ∈ holes M, wdeg x v ≤ 1 + 1 / K) ∧ (∀ v, v ∉ holes M → wdeg x v ≤ 1) ∧
        IsWeight (freeE M) W ∧ (∀ v, wdeg W v = bdem M v - (1 - ε) * wdeg x v) ∧
        (∀ v, ε ≤ wdeg W v) ∧ (∀ e ∈ freeE M, (n : ℝ) ^ (-(6 * B + 4 * A + 11)) ≤ W e) ∧
        ∀ u v, W s(u, v) * (wdeg Y u * wdeg Y v) ≤
          (1 + η n) * Y s(u, v) * (wdeg W u * wdeg W v)

/-- Edges transferred from `f` to the reserve: between two pairs of `M^=`, or from a pair of `M^=` to a
hole. -/
def IsMoved (M : Finset (Sym2 (V n))) (k : V n → ℝ) (e : Sym2 (V n)) : Prop :=
  ∃ u v, e = s(u, v) ∧ u ∈ levelEnds M k ∧ (v ∈ levelEnds M k ∨ v ∈ holes M)

open Classical in
/-- `J₀`. -/
noncomputable def movedW (M : Finset (Sym2 (V n))) (k : V n → ℝ) (f : Sym2 (V n) → ℝ) :
    Sym2 (V n) → ℝ := fun e => if IsMoved M k e then f e else 0

/-- **The lemma on extreme ranks**: (D4) for every selection carried by the support of `f - J₀`, with
`𝓑 = supp (B + J₀)`, for `n` large in terms of `c, C`. -/
def StepExtremes : Prop :=
  ∀ c C : ℝ, 0 < c → 0 < C → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Finset (Sym2 (V n))) (f G₀ B : Sym2 (V n) → ℝ) (Sat : Finset (V n))
    (k : V n → ℝ), IsMaximalMatchingOf (Q n) M → RankData c C M f G₀ B Sat k →
    ∀ G ⊆ wsupp (fun e => f e - movedW M k f e), (∀ v, deg G v ≤ bdem M v) →
      ExtremeRanks M k (wsupp fun e => B e + movedW M k f e) G

end Combined
